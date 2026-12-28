export const rounds = {
  practice: {
    file: 'Practice.md', title: 'Practice — the old till',
    claim: 'For every deposit from 0 to 255 credits, the sum of the two balances modulo 256 equals the deposit'
  },
  audit: {
    file: 'Audit.md', title: 'Audit — the full count',
    claim: 'For every deposit from 0 to 255 credits, the full sum of the two balances, without rollover, equals the deposit'
  }
}

export const honest = `fn split(deposit: u8) -> (u8, u8) {
    let half = deposit / 2;
    (half, deposit - half)
}`

export const validPair = n => Number.isInteger(n) && n >= 0 && n <= 65535
export const balances = n => [n >> 8, n & 255]
export const sum = n => (n >> 8) + (n & 255)
export const discrepancy = (round, rows) => rows.findIndex((n, d) =>
  (round === 'practice' ? sum(n) % 256 : sum(n)) !== d)

export const trace = (rows, n) => `Deposit ${n}: ${balances(rows[n]).join(' and ')}.`

export async function sha256(bytes) {
  const hash = await crypto.subtle.digest('SHA-256', bytes)
  return Array.from(new Uint8Array(hash), x => x.toString(16).padStart(2, '0')).join('')
}

export function leanReceipt({ round, sourceDigest, digest, rows }) {
  if (!Object.hasOwn(rounds, round) || ![sourceDigest, digest].every(s =>
    typeof s === 'string' && s.length === 64 && /^[0-9a-f]{64}$/.test(s)) ||
    !Array.isArray(rows) || rows.length !== 256 || !Array.from(rows).every(validPair)) {
    throw Error('Invalid receipt data.')
  }
  const { file, title, claim } = rounds[round]
  const n = discrepancy(round, rows)
  const witness = n < 0 ? '' : `theorem counterexample : (counted ⟨${n}, by decide⟩ == ${n}) = false := by rfl\n\n`
  const example = n < 0 ? '' : `\n    [(\`balanced, some ⟨← \`((${n} : Fin 256)), "${trace(rows, n)}"⟩)]`
  return `import Bureau
open ProvablyHarmless
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def rustSHA256 := "${sourceDigest}"
def wasmSHA256 := "${digest}"
def receipts : Array (Nat × Nat) := #[
  ${rows.map(x => `(${balances(x).join(', ')})`).join(',\n  ')}]

def counted (d : Fin 256) : Nat :=
  let (a, b) := receipts[d.val]'d.isLt
  Bureau.Bank.total ⟨a, b, 0⟩${round === 'practice' ? ' % 256' : ''}

${witness}run_cmd markdown "bureau/audit/${file}" "${title}" do
  guarantees [
    ("${claim}", \`balanced, ← \`(∀ d : Fin 256, counted d = d.val),
      ← \`(tactic| decide +kernel))]${example}

#print axioms ${n < 0 ? 'balanced' : 'counterexample'}
`
}
