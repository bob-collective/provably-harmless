import { validPair, sha256, sum } from './receipt.mjs'

self.onmessage = async ({ data: { bytes, deposit, digest } }) => {
  try {
    if (await sha256(bytes) !== digest) throw Error()
    const { instance } = await WebAssembly.instantiate(bytes, {})
    const pair = instance.exports.accounts(deposit)
    if (!validPair(pair)) throw Error()
    self.postMessage({ pair, total: sum(pair) })
  } catch { self.postMessage({ error: 'The worker couldn’t replay this Wasm.' }) }
}
