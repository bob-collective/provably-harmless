import { execFile } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { mkdtemp, readFile, rename, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { join } from 'node:path'
import { promisify } from 'node:util'
import { discrepancy, honest, leanReceipt, rounds, sha256, trace, validPair } from './receipt.mjs'

const run = promisify(execFile)
const read = name => readFile(new URL(name, import.meta.url), 'utf8')
const maxSource = 8192
const prefix = '/audit/'
const policy = "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; form-action 'none'; base-uri 'none'; object-src 'none'"

function runWithInput(file, args, input, options) {
  const task = run(file, args, { maxBuffer: 128 * 1024, ...options })
  task.child.stdin.on('error', () => {})
  task.child.stdin.end(input)
  return task
}

function enumerate() {
  const { statSync, readFileSync } = process.getBuiltinModule('node:fs')
  const fail = message => { console.error(`audit: ${message}`); process.exit(2) }
  if (statSync('split.wasm').size > 65536) fail('The compiled program exceeds 64 KiB.')
  const bytes = readFileSync('split.wasm')
  const mod = new WebAssembly.Module(bytes)
  if (WebAssembly.Module.imports(mod).length) fail('The program must not import anything.')
  const rows = Array.from({ length: 256 }, (_, n) => {
    try {
      const pair = new WebAssembly.Instance(mod).exports.accounts(n)
      if (!Number.isInteger(pair) || pair < 0 || pair > 65535) fail(`Invalid balances on deposit ${n}.`)
      return pair
    } catch { fail(`The program stopped on deposit ${n}. Check for overflow or a panic.`) }
  })
  process.stdout.write(JSON.stringify({ wasm: bytes.toString('base64'), rows }))
}

const compile = `/rust/bin/rustc --edition 2021 --target wasm32-unknown-unknown --crate-type cdylib \
  -C overflow-checks=yes -C opt-level=s -C panic=abort -C strip=symbols \
  -C link-arg=--threads=1 -C link-arg=--max-memory=2097152 -o split.wasm -
exec node --v8-pool-size=2 -e "$1"`

class SubmissionError extends Error {}

async function collect(source) {
  const name = `bureau-audit-${randomUUID()}`
  let stdout
  try {
    ({ stdout } = await runWithInput('docker', ['run', '--name', name, '--pull=never', '--rm', '-i',
      '--network=none', '--read-only', '--cap-drop=ALL', '--security-opt=no-new-privileges',
      '--ipc=none', '--log-driver=none', '--user=65534:65534', '--cpus=1', '--pids-limit=64',
      '--memory=512m', '--memory-swap=512m', '--ulimit', 'core=0',
      '--tmpfs', '/tmp:noexec,nosuid,nodev,size=16m,mode=1777',
      ...['HTTP_PROXY', 'HTTPS_PROXY', 'FTP_PROXY', 'NO_PROXY', 'ALL_PROXY'].flatMap(key =>
        ['--env', `${key}=`, '--env', `${key.toLowerCase()}=`]),
      '-w', '/tmp', 'bureau-audit', 'timeout', '-k', '1', '8', 'sh', '-ec', compile,
      'audit', `(${enumerate.toString()})()`], `#![no_std]
mod player {
${source}
    pub(super) fn accounts(deposit: u8) -> (u8, u8) { split(deposit) }
}
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }
#[no_mangle]
pub extern "C" fn accounts(deposit: u8) -> u16 {
    let (a, b) = player::accounts(deposit);
    u16::from_be_bytes([a, b])
}`, { timeout: 15000 }))
  } catch (error) {
    if (error.code === 'ENOENT') throw Error('Docker isn’t installed or isn’t on PATH.')
    if (error.code === 125) throw Error(error.stderr.trim() || 'Docker couldn’t start the audit image.')
    if (error.killed || error.code === 'ERR_CHILD_PROCESS_STDIO_MAXBUFFER') {
      await run('docker', ['rm', '-f', name], { timeout: 3000 }).catch(() => {})
    }
    if (error.killed || [124, 137].includes(error.code)) {
      throw new SubmissionError('The split ran out of time or resources. It must finish on every deposit.')
    }
    const detail = error.stderr?.match(/^audit: (.+)$/m)?.[1]
    if (error.code === 2 && detail) throw new SubmissionError(detail)
    if (error.code === 1 && error.stderr) throw new SubmissionError(error.stderr.slice(0, 1300))
    throw error
  }
  const { wasm, rows } = JSON.parse(stdout)
  const bytes = Buffer.from(wasm, 'base64')
  if (!bytes.length || bytes.length > 65536 || !Array.isArray(rows) ||
      rows.length !== 256 || !rows.every(validPair)) throw Error('Invalid sandbox output.')
  return { bytes, wasm, rows, digest: await sha256(bytes), sourceDigest: await sha256(Buffer.from(source)) }
}

export async function verify(table) {
  const proof = leanReceipt(table)
  const { round, rows } = table
  const n = discrepancy(round, rows)
  const { file, claim } = rounds[round]
  let stdout, code = 0
  try {
    ({ stdout } = await runWithInput('lake', ['env', 'lean', '--stdin', '--json', '-j1', '-M4096'],
      proof, { timeout: 12000 }))
  } catch (error) {
    if (error.code !== 1 || error.killed) throw error
    stdout = error.stdout
    code = error.code
  }
  const messages = stdout.trim().split('\n').map(line => JSON.parse(line))
  const errors = messages.filter(message => message.severity === 'error')
  const axiomFree = name => messages.some(message => message.severity === 'information' &&
    message.data === `'${name}' does not depend on any axioms`)
  if (n < 0 && code === 0 && !errors.length && axiomFree('balanced')) return { proof, passed: true }
  const rejection = `broken guarantee: ${claim}.\n${n < 0 ? '' : trace(rows, n)}`
  if (n >= 0 && code === 1 && errors.length === 1 && axiomFree('counterexample') &&
      errors[0].data.replace(/^([^:]+):\d+: /, '$1: ') === `bureau/audit/${file}: ${rejection}`) {
    return { proof, passed: false }
  }
  throw Error(`Unverified receipt: ${stdout.slice(0, 1400)}`)
}

async function assets(local) {
  const html = (await read('index.html')).replace('{{mode}}', local ? 'local' : 'static')
    .replace('{{home}}', local ? prefix : '/#bank')
    .replace('{{csp}}', policy)
    .replace('{{drawings}}', await read('../drawings.svg'))
    .replace('{{style}}', await read('../paper.css') + await read('audit.css'))
  const files = new Map([['index.html', ['text/html', html]]])
  for (const name of ['page.mjs', 'receipt.mjs', 'replay.mjs', 'Practice.md', 'Audit.md']) {
    files.set(name, [name.endsWith('.mjs') ? 'text/javascript' : 'text/plain', await read(name)])
  }
  return files
}

async function build() {
  const root = '.lake/bureau/public'
  const index = join(root, 'index.html')
  const html = await readFile(index, 'utf8')
  const bankStory = "$('#story').textContent = c.story"
  const bankLink = `${bankStory}
  if (online && c.id === 'bank') {
    const link = document.createElement('a')
    link.href = './audit/'
    link.textContent = 'The surprise audit →'
    link.style.cssText = 'color: var(--blue); text-decoration: underline'
    $('#story').append(' ', link)
  }`
  if (html.split(bankStory).length !== 2) throw Error('Run lake exe bureau before building the challenge.')
  const files = await assets(false)
  const specimens = [
    { id: 'cashier', label: 'Cashier’s split', source: honest },
    { id: 'night', label: 'Night shift’s split', source: `fn split(deposit: u8) -> (u8, u8) {
    (deposit.wrapping_add(1), 255)
}` }
  ]
  for (const specimen of specimens) {
    const { bytes, rows, digest, sourceDigest } = await collect(specimen.source)
    Object.assign(specimen, { rows, digest, sourceDigest, results: {} })
    files.set(`${specimen.id}.wasm`, [null, bytes])
    for (const round of Object.keys(rounds)) {
      const { proof, passed } = await verify({ ...specimen, round })
      const expected = specimen.id === 'cashier' || round === 'practice'
      if (passed !== expected || (specimen.id === 'night' && (rows[42] !== 0x2bff || discrepancy('audit', rows) !== 0))) {
        throw Error('Unexpected specimen result.')
      }
      specimen.results[round] = passed
      files.set(`${specimen.id}-${round}.lean`, [null, proof])
    }
  }
  files.set('specimens.json', [null, JSON.stringify(specimens)])
  const stage = await mkdtemp(join(root, '.audit-'))
  try {
    for (const [name, [, body]] of files) await writeFile(join(stage, name), body)
    const target = join(root, 'audit')
    await rm(target, { recursive: true, force: true })
    await rename(stage, target)
    if (!html.includes(bankLink)) {
      const updated = join(root, '.bank-audit-index.html')
      await writeFile(updated, html.replace(bankStory, bankLink))
      await rename(updated, index)
    }
  } finally { await rm(stage, { recursive: true, force: true }) }
  console.log(`Static challenge: ${root}/audit/`)
}

async function serve() {
  const files = await assets(true)
  files.set('', files.get('index.html'))
  let busy = false
  createServer({ headersTimeout: 5000, requestTimeout: 8000, connectionsCheckingInterval: 1000 }, async (req, res) => {
    const send = (status, data, type = 'application/json') => {
      res.writeHead(status, { 'Content-Type': `${type}; charset=utf-8`, 'Cache-Control': 'no-store',
        'Content-Security-Policy': `${policy}; frame-ancestors 'none'`,
        'X-Content-Type-Options': 'nosniff', 'X-Frame-Options': 'DENY' })
      res.end(type === 'application/json' ? JSON.stringify(data) : data)
    }
    const host = req.headers.host
    if (!['127.0.0.1:8412', 'localhost:8412'].includes(host)) return send(403, { error: 'Local play only.' })
    if (req.method === 'GET' && req.url.startsWith(prefix) && files.has(req.url.slice(prefix.length))) {
      const [type, body] = files.get(req.url.slice(prefix.length))
      return send(200, body, type)
    }
    if (req.method !== 'POST' || req.url !== `${prefix}prove`) return send(404, {})
    if (req.headers.origin !== `http://${host}` || req.headers['content-type'] !== 'text/plain') return send(403, {})
    if (busy) return send(429, { error: 'The clerk is busy. Give it a moment.' })
    busy = true
    try {
      const maxBody = maxSource + 'practice\n'.length
      const tooLong = () => {
        res.setHeader('Connection', 'close')
        send(413, { error: 'Keep your Rust under 8 KiB.' })
      }
      if (Number(req.headers['content-length']) > maxBody) return tooLong()
      const parts = []
      let size = 0
      for await (const chunk of req.iterator({ destroyOnReturn: false })) {
        if ((size += chunk.length) > maxBody) return tooLong()
        parts.push(chunk)
      }
      let text
      try { text = new TextDecoder('utf-8', { fatal: true }).decode(Buffer.concat(parts)) }
      catch { return send(400, { error: 'Submit UTF-8 Rust source.' }) }
      const newline = text.indexOf('\n')
      const round = text.slice(0, newline), source = text.slice(newline + 1)
      if (newline < 0 || !Object.hasOwn(rounds, round)) return send(400, { error: 'Choose a round.' })
      if (Buffer.byteLength(source) > maxSource) return tooLong()
      const { wasm, rows, digest, sourceDigest } = await collect(source)
      const result = await verify({ round, rows, digest, sourceDigest })
      send(200, { round, wasm, rows, digest, sourceDigest, ...result })
    } catch (error) {
      if (req.aborted) return
      if (error instanceof SubmissionError) return send(422, { error: error.message })
      console.error(error.message.slice(0, 1500))
      send(422, { error: 'The bank couldn’t check this submission. See the local terminal.' })
    } finally { busy = false }
  }).listen(8412, '127.0.0.1', () => console.log('Open http://127.0.0.1:8412/audit/'))
}

if (import.meta.main) {
  try {
    if (process.argv[2] === 'build') await build()
    else if (process.argv[2] === 'serve') await serve()
    else throw Error('Usage: node bureau/audit/audit.mjs <build | serve>')
  } catch (error) {
    console.error(error.message)
    process.exitCode = 1
  }
}
