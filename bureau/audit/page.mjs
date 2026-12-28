import { balances, discrepancy, honest, leanReceipt, rounds, sha256, sum } from './receipt.mjs'

const $ = id => document.getElementById(id)
const local = document.body.dataset.mode === 'local'
const source = $('source'), round = $('round'), specimen = $('specimen'), deposit = $('deposit')
const prove = $('prove'), replay = $('replay'), status = $('status'), finding = $('finding')
const specimens = new Map()
const encoder = new TextEncoder()
let ready = false, receipt, worker, timer, request, downloads = []

function clearReplay() {
  worker?.terminate()
  clearTimeout(timer)
  worker = undefined
  finding.textContent = ''
  finding.classList.remove('win')
  replay.disabled = !receipt?.passed || deposit.value === '' || !deposit.validity.valid
}

function clearReceipt() {
  request?.abort()
  request = receipt = undefined
  clearReplay()
  deposit.disabled = true
  deposit.value = ''
  $('evidence').hidden = true
  $('digest').textContent = ''
  for (const url of downloads) URL.revokeObjectURL(url)
  downloads = []
  $('lean').removeAttribute('href')
  $('wasm').removeAttribute('href')
  status.textContent = ''
  prove.disabled = !ready
}

function chooseRound() {
  clearReceipt()
  const { file, claim } = rounds[round.value]
  $('rule').href = file
  $('statement').textContent = `${claim}.`
}

async function get(path, signal, options) {
  const reply = await fetch(path, { signal, ...options })
  if (!reply.ok) {
    const detail = local ? await reply.json() : null
    throw Error(detail?.error || 'The bank couldn’t load the evidence.')
  }
  return reply
}

async function check(selectedRound, text, sample, signal) {
  let data, bytes
  if (local) {
    data = await (await get('prove', signal, {
      method: 'POST', headers: { 'Content-Type': 'text/plain' }, body: `${selectedRound}\n${text}`
    })).json()
    bytes = Uint8Array.from(atob(data.wasm), c => c.charCodeAt(0))
  } else {
    const [wasm, lean] = await Promise.all([
      get(`${sample.id}.wasm`, signal), get(`${sample.id}-${selectedRound}.lean`, signal)
    ])
    bytes = new Uint8Array(await wasm.arrayBuffer())
    data = { ...sample, round: selectedRound, proof: await lean.text(), passed: sample.results[selectedRound] }
  }
  if (!bytes.length || bytes.length > 65536 || data.round !== selectedRound ||
      data.sourceDigest !== await sha256(encoder.encode(text)) || data.digest !== await sha256(bytes) ||
      data.proof !== leanReceipt(data) || data.passed !== (discrepancy(selectedRound, data.rows) === -1)) {
    throw Error('The receipt doesn’t match this Rust, round and Wasm.')
  }
  return { ...data, bytes }
}

round.onchange = chooseRound
source.oninput = clearReceipt
specimen.onchange = () => {
  clearReceipt()
  source.value = specimens.get(specimen.value).source
}
deposit.oninput = clearReplay
chooseRound()

prove.onclick = async () => {
  clearReceipt()
  prove.disabled = true
  status.textContent = local ? 'Compiling, counting and checking with Lean…' : 'Checking the published evidence…'
  const controller = new AbortController()
  request = controller
  const selectedRound = round.value
  const text = source.value
  const id = specimen.value
  try {
    const evidence = await check(selectedRound, text, specimens.get(id),
      AbortSignal.any([controller.signal, AbortSignal.timeout(35000)]))
    if (request !== controller || selectedRound !== round.value || text !== source.value || id !== specimen.value) return
    receipt = { ...evidence, text, id }
    const { rows, proof, digest, bytes, passed } = receipt
    downloads = [
      URL.createObjectURL(new Blob([proof], { type: 'text/plain' })),
      URL.createObjectURL(new Blob([bytes], { type: 'application/wasm' }))
    ]
    ;[$('lean').href, $('wasm').href] = downloads
    $('digest').textContent = digest
    $('evidence').hidden = false
    if (passed) {
      status.textContent = 'Lean accepted the selected guarantee for all 256 deposits. Pick a deposit to count again.'
      deposit.disabled = false
    } else {
      const n = discrepancy(selectedRound, rows)
      const [a, b] = balances(rows[n])
      const total = a + b
      const counted = selectedRound === 'practice' ? `${total} mod 256 = ${total % 256}` : `${total}`
      status.textContent = `Lean rejected the guarantee. Deposit ${n} gives ${a} and ${b}; the count is ${counted}, not ${n}. No replay.`
    }
  } catch (error) {
    if (request === controller) {
      clearReceipt()
      status.textContent = error.name === 'TimeoutError' ? 'The check timed out.' : error.message
    }
  } finally {
    if (request === controller) {
      request = undefined
      prove.disabled = false
    }
  }
}

replay.onclick = () => {
  if (!receipt?.passed || !deposit.validity.valid || deposit.value === '') return
  const { rows, bytes, digest, round: selectedRound, text, id } = receipt
  const stillSelected = () => selectedRound === round.value && text === source.value && id === specimen.value
  if (!stillSelected()) return clearReceipt()
  clearReplay()
  const n = deposit.valueAsNumber
  let instance
  try { instance = new Worker(new URL('replay.mjs', import.meta.url), { type: 'module' }) }
  catch { finding.textContent = 'The browser couldn’t start the replay worker.'; return }
  worker = instance
  replay.disabled = true
  finding.textContent = 'Counting again…'
  const finish = (text, win = false) => {
    if (worker !== instance) return
    if (!stillSelected()) return clearReceipt()
    clearReplay()
    finding.classList.toggle('win', win)
    finding.textContent = text
  }
  timer = setTimeout(() => finish('Replay timed out. No result.'), 2500)
  instance.onerror = () => finish('The browser couldn’t start the replay worker.')
  instance.onmessage = ({ data: { pair, total, error } }) => {
    if (error) return finish(error)
    if (pair !== rows[n] || total !== sum(pair)) return finish('Replay doesn’t match the checked table. No result.')
    const [a, b] = balances(pair)
    const count = `${a} + ${b} = ${total} credits on a deposit of ${n}.`
    const win = selectedRound === 'practice' && total !== n
    finish(`${count} ${win ? `Loophole found! The old till displays ${total % 256}.` : 'The books balance.'}`, win)
  }
  instance.postMessage({ bytes, deposit: n, digest })
}

try {
  if (local) {
    $('write').textContent = '1. Write the split'
    source.readOnly = false
    source.value = honest
    $('check-note').textContent = 'Write fn split(deposit: u8) -> (u8, u8). Your function must return two balances for every deposit.'
  } else {
    $('check-note').textContent = 'Before publishing, we compiled both programs and used Lean to check each round’s claim against the results for all 256 deposits. Your browser checks the published files against the receipt without running Lean.'
    $('local-play').hidden = false
    prove.textContent = 'Check published results'
    for (const sample of await (await get('specimens.json', AbortSignal.timeout(8000))).json()) {
      specimens.set(sample.id, sample)
      specimen.add(new Option(sample.label, sample.id))
    }
    $('specimens').hidden = false
    specimen.disabled = false
    specimen.onchange()
  }
  ready = true
  prove.disabled = false
} catch { status.textContent = 'Couldn’t load the published Rust specimens.' }
