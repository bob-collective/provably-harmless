export function points({editions, par}, run) {
  if (!Array.isArray(run) || run.length <= par || run.length > par + 42) return 0
  const [fix, ...moves] = run
  if (!Number.isInteger(fix) || fix < 1 || fix >= editions.length || editions[fix].rows.some(r => r.harm)) return 0
  const {rows} = editions[0]
  let row = rows[0]
  for (const move of moves) {
    if (row.won || !Number.isInteger(move) || move < 0 || move >= row.next.length) return 0
    const next = rows[row.next[move]]
    if (next === row) return 0
    row = next
  }
  return row.won ? 42 - (moves.length - par) : 0
}

export function nickname(value) {
  if (typeof value !== 'string') return null
  const name = value.normalize('NFKC').trim().replace(/ +/g, ' ')
  return /^[\p{L}\p{N}][\p{L}\p{M}\p{N} ._’'-]{0,19}$/u.test(name) ? name : null
}
