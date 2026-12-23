import { BlobError, BlobPreconditionFailedError, get, put } from '@vercel/blob'
import games from '../games.json' with { type: 'json' }
import { nickname, points } from '../score.mjs'

const path = 'scores.json'
const hidden = new Set(process.env.HIDDEN_NAMES?.split(',').map(name => nickname(name)?.toLowerCase()))
const visible = ({name}) => !hidden.has(name.toLowerCase())
const reply = (data, status = 200) => Response.json(data, {status, headers: {'cache-control': 'no-store'}})

function entry(body) {
  const name = nickname(body?.name)
  const runs = body?.runs
  if (!name || !Array.isArray(runs) || runs.length !== games.length) return null
  let score = 0
  for (const [i, run] of runs.entries()) {
    if (run === null) continue
    const earned = points(games[i], run)
    if (!earned) return null
    score += earned
  }
  return score ? {name, score} : null
}

async function leaderboard(player) {
  if (player && !visible(player)) return reply(null, 403)
  for (let attempt = 0; attempt < 3; attempt++) {
    const file = await get(path, {access: 'private', useCache: false})
    const stored = file ? await new Response(file.stream).json() : []
    const scores = hidden.size ? stored.filter(visible) : stored
    if (!player) return reply(scores)
    const previous = scores.find(s => s.name.toLowerCase() === player.name.toLowerCase())
    if (previous?.score >= player.score) return reply(scores)
    if (previous) player.name = previous.name
    const ranked = scores.filter(s => s !== previous).concat(player).sort((a,b) => b.score - a.score).slice(0, 100)
    if (!ranked.includes(player)) return reply(scores)
    try {
      await put(path, JSON.stringify(ranked), {
        access: 'private', contentType: 'application/json',
        allowOverwrite: !!file, ifMatch: file?.blob.etag
      })
      return reply(ranked)
    } catch (error) {
      if (error instanceof BlobPreconditionFailedError) continue
      if (!file && error instanceof BlobError && error.message.includes('already exists')) continue
      throw error
    }
  }
  return reply(null, 409)
}

export default {
  async fetch(request) {
    if (request.method === 'GET') return leaderboard()
    if (request.method !== 'POST') return new Response(null, {status: 405, headers: {Allow: 'GET, POST'}})
    if (request.headers.get('content-type')?.split(';')[0] !== 'application/json') return reply(null, 415)
    if (Number(request.headers.get('content-length')) > 2048) return reply(null, 413)
    const text = await request.text()
    if (text.length > 2048) return reply(null, 413)
    let body
    try { body = JSON.parse(text) } catch { return reply(null, 400) }
    const player = entry(body)
    return player ? leaderboard(player) : reply(null, 422)
  }
}
