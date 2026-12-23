const $ = selector => document.querySelector(selector)
const { games, lean, license } = JSON.parse($('#rules').textContent)
const icon = name => `<svg aria-hidden="true"><use href="#${name}"/></svg>`
const cases = [
  {
    id: 'restaurant', label: 'Pizza',
    reason: 'There’s a box for “delivered” and another for “refunded”. You can only tick each box once. That promise says nothing about ticking both.',
    story: 'Your pizza was due last Tuesday. “It’s still Tuesday,” says the man at the restaurant. You can hear him turning the pages of a calendar.',
    goal: 'Get the pizza and your money back.',
    how: 'Use each button once, in any order. Dispatch sends the driver out. To get a refund, you have to cancel before delivery.',
    hints: ['Cancel while the pizza’s still in the kitchen and it’ll stay there.', 'Ask for your money back while the driver’s on the road.'],
    punch: '“Sorry about the wait,” says the driver.',
    why: 'The restaurant refunded you. Nobody rang the driver.',
    proof: 'Now the restaurant calls the driver back when it pays you. If the pizza’s already arrived, it’s too late for a refund.',
    failed: 'That’s exactly when you asked for your money back. The driver’s still coming.',
    board(row, log) {
      const slots = this.moves.map((_, i) => {
        const slip = log[i]
        if (!slip) return `<div class="slot ${i === log.length ? 'current' : ''}"><small>${i + 1}</small></div>`
        const label = this.moves[slip.move]
        return `<button class="slot ${slip.changed ? 'filed' : 'void'}" data-rewind="${i}" aria-label="Undo from ${label}"><small>${i + 1}</small>${label}<em>${slip.changed ? 'Done' : 'Ignored'}</em></button>`
      }).join('')
      return `<div class="slips">${this.moves.map((m, i) => `<button data-move="${i}" ${log.some(x => x.move === i) ? 'disabled' : ''}>${icon(m.toLowerCase())}${m}</button>`).join('')}</div><div class="timeline">${slots}</div>`
    },
    status([out, cancelled, pizzas, refunds]) {
      return [pizzas ? 'Pizza delivered' : out ? (cancelled ? 'Cancelled, driver still coming' : 'Out for delivery') : cancelled ? 'Order cancelled' : 'In the kitchen', refunds ? 'Refund paid' : 'No refund'].join(' · ')
    },
    note(log) {
      if (log.length === 4) return 'Tap a step to undo it and everything after it.'
      if (log.length && !log.at(-1).changed) return ['The driver hasn’t left yet.', 'You need to cancel before the pizza arrives.', 'You’ve already cancelled.', 'Too late. You’ve got the pizza.'][log.at(-1).move]
    }
  },
  {
    id: 'bank', label: 'Bank',
    reason: 'Two accounts can hold at most 60 credits between them. Even if you round up, half of that can’t be more than 30.',
    story: 'It costs 43 credits to close your three bank accounts. You have 42. There’s quite a queue behind you.',
    goal: 'Turn 42 credits into 43.',
    how: 'Pick two accounts. The cashier adds up the balances, splits the money equally and rounds both halves up.',
    hints: ['What happens if the two balances add up to an odd number?', 'Try B + C, then A + B. Now find a pair that adds up to 31.'],
    punch: 'The cashier counts again.',
    why: 'There was one credit left over. Both accounts got it.',
    proof: 'Now the cashier puts the odd credit in just one account. You’re still a credit short of closing them.',
    failed: 'Rounding down loses a credit instead. The bank’s rather keen on this one.',
    board({view: balances}) {
      const accounts = ['A','B','C'].map((m, i) => `<div class="account"><small>Account ${m}</small><div class="coins" style="--n:${balances[i]}"></div><strong>${balances[i]}</strong></div>`)
      return `<div class="vault">${accounts.join('')}</div><div class="pairs">${this.moves.map((m, i) => `<button data-move="${i}">${m}</button>`).join('')}</div>`
    },
    status(s) { return `${s[0]} + ${s[1]} + ${s[2]} = ${s[3]} credits` }
  },
  {
    id: 'earth', label: 'Earth',
    reason: 'The clerk checks all five boxes. Even one extra stamp on Tuesday or Thursday sends the form straight back.',
    story: 'You signed the order to demolish Earth on Wednesday. The other two members of the committee have asked for time to move house.',
    goal: 'Sign Monday, Wednesday and Friday only.',
    how: 'Tap a day to stamp it and the days on either side. Stamping a box twice leaves it blank.',
    hints: ['You need to sign Monday. There are only two buttons that can do it.', 'Try Monday, then Wednesday. Which stamp will change the last three boxes?'],
    punch: '“Where to?” asks the man with the van.',
    why: 'The clerk counted three signatures. All yours.',
    proof: 'Now the clerk wants three different people. You can stamp away all week and Earth will still be here.',
    failed: 'Of course the signatures match. You signed all three.',
    board({view}) {
      return `<div class="permit">${this.moves.map((m, i) => `<button data-move="${i}" aria-pressed="${view[i]}">${m}<span class="box">${view[i] ? '<b>ME</b>' : ''}</span><small>${i % 2 ? 'Blank' : 'Sign'}</small></button>`).join('')}</div>`
    },
    status(view) { return `${view.slice(0,5).filter(Boolean).length} signed · ${view[6] ? 'Demolition approved' : view[5] ? 'One signer. Refused.' : 'Earth still here'}` }
  },
  {
    id: 'towels', label: 'Towels',
    reason: 'The attendant crosses each name off the list as you use it. There’s no rubber on the end of his pencil.',
    story: 'The pool attendant knows you by sight. Fortunately, he’s under strict instructions to go by the name on your card.',
    goal: 'Collect all seven towels.',
    how: 'You start as JOE with one towel. For each new towel, change exactly one letter in your name. You can’t use a name twice.',
    hints: ['There’s only one way in or out of ROY. Where should it go?', 'Go from JON to JAN. Save RON for the second-to-last towel.'],
    punch: '“See you tomorrow, Joe.”',
    why: 'You’ve used every name on the list. He’s given you a towel for each one.',
    proof: 'He can go by sight now. You got your towel when you came in.',
    failed: 'You can still have a towel for J, another for D and a third for R.',
    board({view:{names}}) {
      const ladder = this.moves.map((_,i) => `<span class="${i === names.length-1 ? 'current' : ''}">${names[i] ?? '···'}</span>`)
      return `<div class="ladder">${ladder.join('')}</div><div class="names">${this.moves.map((m, i) => `<button data-move="${i}" ${names.includes(m) ? 'disabled' : ''}>${m}</button>`).join('')}</div>`
    },
    status({names,count}) { return `${names.at(-1)} · ${count} ${count === 1 ? 'towel' : 'towels'}` }
  }
]
const records = cases.map((c, i) => {
  Object.assign(c, games[i])
  let saved
  try { saved = JSON.parse(localStorage.getItem('bureau.' + c.id)) } catch {}
  const best = Number.isSafeInteger(saved?.best) && saved.best > 0 ? saved.best : null
  const run = points(c, saved?.run) ? saved.run : null
  return { original: [], trial: [], mode: 'original', hints: 0, best, closed: !!best && saved.closed === true, run, amendment: 0 }
})
let index, c, record
const online = location.protocol !== 'file:'
function save() {
  const {best, closed, run} = record
  try { localStorage.setItem('bureau.' + c.id, JSON.stringify({best, closed, run})) } catch {}
}
function total() {
  return records.reduce((sum, r, i) => sum + points(games[i], r.run), 0)
}
function edition() {
  return c.editions[record.mode === 'original' ? 0 : record.amendment]
}
function position(log) {
  return log.at(-1)?.row ?? edition().rows[0]
}
function play(log, move) {
  const before = position(log)
  const row = edition().rows[before.next[move]]
  if (row === before && (c.id === 'towels' || c.id === 'bank' && record.mode !== 'review')) return false
  log.push({move, changed: row !== before, row})
  return true
}
function navigation() {
  $('nav').innerHTML = cases.map(({id, label}, i) => `<a href="#${id}" ${i === index ? 'aria-current="page"' : ''}><small>0${i+1}</small>${label}${records[i].closed ? '<span aria-label="closed">✓</span>' : ''}</a>`).join('')
  $('#points').textContent = `${total()} pts`
  $('#boardLabel').textContent = online ? 'Leaderboard' : 'Scorecard'
}
function openCase() {
  index = Math.max(0, cases.findIndex(g => '#' + g.id === location.hash))
  c = cases[index]
  record = records[index]
  document.title = `${c.title} · Provably Harmless`
  navigation()
  $('#file').textContent = `Case ${index + 1} of ${cases.length}`
  $('#art').innerHTML = `<use href="#${c.id}-art"/>`
  $('h1').textContent = c.title
  $('#story').textContent = c.story
  render()
  scrollTo(0,0)
}
function render() {
  const reviewing = record.mode === 'review'
  const trial = record.mode === 'trial'
  $('#desk').hidden = reviewing
  $('#repair').hidden = !reviewing
  $('#promise').textContent = trial ? c.wanted : c.promise
  if (reviewing) return amend()
  $('#trial').hidden = !trial
  $('#trial span').textContent = edition().text
  $('#goal').textContent = c.goal
  $('#how').textContent = trial ? 'Try the same trick again, or look for another way round the new rule.' : c.how
  const log = record[record.mode]
  const row = position(log)
  const n = log.length
  if (row.won && (!record.best || record.best > n)) {
    record.best = n
    save()
  }
  $('#best').textContent = `${n} ${n === 1 ? 'move' : 'moves'}` + (record.best && !trial ? ` · Best ${record.best}` : '')
  $('#board').innerHTML = c.board(row, log)
  $('[data-do="undo"]').disabled = $('[data-do="reset"]').disabled = !n
  $('[data-do="hint"]').hidden = trial
  $('[data-do="hint"]').disabled = row.won
  if (row.won) $('#board').querySelectorAll('[data-move]').forEach(button => { button.disabled = true })
  const stuck = c.id === 'towels' && row.next.every(i => edition().rows[i] === row)
  const message = row.won ? '' : trial ? (n ? 'The fix holds.' : '') : c.note?.(log) || (stuck ? 'No names left that fit. Undo a move and try again.' : '')
  $('#notice').innerHTML = `<b>${c.status(row.view)}</b>${message ? `<span>${message}</span>` : ''}`
  $('#result').hidden = !row.won
  if (!row.won) return
  $('#result').innerHTML = `<div><small>Loophole found</small><h3>${c.punch}</h3><p>${c.why}</p></div><button class="primary" data-do="amend">Fix the rule ${icon('arrow')}</button>`
}
function amend() {
  $('#wanted').textContent = c.wanted
  $('#promise').textContent = c.promise
  $('#crossout').textContent = c.editions[0].text
  $('#choices').innerHTML = c.editions.slice(1).map(({text}, i) => `<button data-choice="${i+1}" aria-pressed="${record.amendment === i+1}"><small>${i ? 'B' : 'A'}</small>${text}</button>`).join('')
  $('#report').innerHTML = ''
  if (!record.amendment) return
  const {rows} = edition()
  const filed = record.original
  $('#best').textContent = `${filed.length} moves · Best ${record.best}`
  const log = []
  for (const {move} of filed) play(log, move)
  const holds = rows.every(r => !r.harm)
  let award = ''
  if (holds) {
    const run = [record.amendment, ...filed.map(step => step.move)]
    const score = points(c, run)
    if (score > points(c, record.run)) record.run = run
    record.closed = true
    save()
    navigation()
    award = `<button data-do="scores" class="award">${score} ${score === 1 ? 'point' : 'points'} · ${filed.length === c.par ? 'Shortest solution' : `Try for ${c.par} moves`} ${icon('arrow')}</button>`
  }
  const steps = log.map(({move, row}, i) => {
    const changed = c.status(filed[i].row.view) !== c.status(row.view)
    return `<li ${changed ? 'class="different"' : ''}><b>${i+1}. ${c.moves[move]}</b><span>${changed ? `<del>${c.status(filed[i].row.view)}</del> ` : ''}${c.status(row.view)}</span></li>`
  })
  const next = records.findIndex(r => !r.closed)
  if (holds) $('#promise').textContent = c.wanted
  const advance = next < 0 ? '<button data-do="scores" class="primary">See your score</button>' :
    `<a class="primary" href="#${cases[next].id}">Next: ${cases[next].label} ${icon('arrow')}</a>`
  $('#report').innerHTML = `
    <div class="verdict ${holds ? 'passed' : ''}"><small>${holds ? 'Case closed' : 'That still leaves a loophole'}</small><p>${holds ? c.proof : c.failed}</p>${award}</div>
    <h3>What happens if you play the same moves?</h3><ol>${steps.join('')}</ol>
    ${holds ? `<p class="proof-note">Lean proved the new rule works for every possible sequence of moves, not just yours.</p>
    <div class="finish"><button data-do="trial">Try to break it</button>${advance}</div>` : '<p class="proof-note">Try the other rule.</p>'}`
}
function show(title, content) {
  $('#details').innerHTML = `<h2 id="dialogTitle" tabindex="-1">${title}</h2>${content}`
  const dialog = $('dialog')
  if (!dialog.open) dialog.showModal()
  $('#dialogTitle').focus({preventScroll:true})
  dialog.scrollTop = 0
}
function explain() {
  const {text, rows} = edition()
  const holds = rows.every(r => !r.harm)
  show('What did Lean prove?', `
    <p><b>${c.promise}</b></p><p>${c.reason}</p>
    ${holds ? `<p><b>${c.wanted}</b></p><p>${c.proof}</p>` : ''}
    <p><b>The rule you’re playing with</b><br>${text}</p>
    <p>Lean is a proof checker. It checked the ${holds ? 'two promises' : 'promise'} above for every sequence of moves, however long.</p>
    <details><summary>How the game uses the proof</summary>
      <p>Lean ${lean} generated ${rows.length} positions with ${c.moves.length} possible moves each. The game looks up what happens next in that table. The proof covers the rules, not the browser or the leaderboard.</p>
      <p><a href="https://github.com/bob-collective/provably-harmless/blob/main/Bureau.md">Read the rules</a> or run <code>lake exe bureau</code> in <a href="https://github.com/bob-collective/provably-harmless">the repository</a>.</p></details>`)
}
const scoringHelp = 'Fix a case in the fewest moves for 42 points. Each extra move costs a point, down to zero. Hints and Undo are free. Only your best solution counts.'
let lastName = ''
function scorecard() {
  const score = total()
  const personal = cases.map(({label}, i) =>
    `<div><dt>${label}</dt><dd>${points(games[i], records[i].run)}</dd></div>`).join('')
  const form = score ? `
    <form id="enter">
      <label for="nickname">Name on the board</label>
      <div><input id="nickname" autocomplete="off" maxlength="20" required><button class="primary">Post score</button></div>
      <p>Use a nickname. Your name and score will be public. We check your moves and keep the best score per name. Names aren’t reserved.</p>
    </form>` : '<p>Find a loophole and fix the rule to post your first score.</p>'
  show(online ? 'Leaderboard' : 'Scorecard', `
    <dl id="tally">${personal}<div><dt>Total</dt><dd>${score}</dd></div></dl>
    ${records.every(r => r.closed) ? '<button data-do="certificate">View certificate</button>' : ''}
    <details><summary>How scoring works</summary><p>${scoringHelp}</p></details>
    ${records.some(r => r.closed && !r.run) ? '<p>Play any closed case worth zero again to earn points for it.</p>' : ''}
    ${online ? `${form}<p id="response" role="status"></p><table id="leaders" hidden><caption>Top 100</caption>
      <thead><tr><th>Rank</th><th>Name</th><th>Points</th></tr></thead><tbody></tbody></table>` :
      '<p>This copy works offline. To join the leaderboard, <a href="https://provably-harmless.vercel.app/">play online</a>.</p>'}`)
  if (!online) return
  const input = $('#nickname')
  const response = $('#response')
  const table = $('#leaders')
  const button = $('#enter button')
  async function load(name) {
    if (button) button.disabled = true
    response.textContent = name ? 'Checking your moves…' : 'Loading scores…'
    try {
      const result = await fetch('/api/scores', {
        signal: AbortSignal.timeout(10000),
        ...(name && {method:'POST', headers:{'content-type':'application/json'},
          body:JSON.stringify({name, runs:records.map(r => r.run)})})
      })
      if (result.status === 429) {
        response.textContent = 'Too many scores at once. Give it a minute, then try again.'
        return
      }
      if (result.status === 403 && name) {
        response.textContent = 'That name isn’t available. Pick another.'
        return
      }
      if (result.status === 422) {
        response.textContent = 'These moves don’t solve the current cases. Refresh the game and try again.'
        return
      }
      if (!result.ok || !result.headers.get('content-type')?.includes('application/json')) {
        response.textContent = 'Couldn’t load the leaderboard. Try again in a moment.'
        return
      }
      const scores = await result.json()
      const rows = table.tBodies[0]
      rows.replaceChildren()
      table.hidden = !scores.length
      response.textContent = scores.length ? '' : 'No scores yet.'
      if (name) {
        lastName = name
        response.textContent = 'That score didn’t make the top 100.'
      }
      let rank = 0
      scores.forEach((entry, i) => {
        if (entry.score !== scores[i-1]?.score) rank = i + 1
        const row = rows.insertRow()
        for (const value of [rank, entry.name, entry.score]) row.insertCell().textContent = value
        if (entry.name.toLowerCase() === name?.toLowerCase()) {
          row.className = 'mine'
          const tied = scores[i-1]?.score === score || scores[i+1]?.score === score
          response.textContent = entry.score > score ? 'There’s a higher score under that name. Try another.' :
            `You’re ${tied ? 'tied at ' : ''}#${rank}.`
        }
      })
    } catch (error) {
      if (!(error instanceof TypeError || error.name === 'TimeoutError')) throw error
      response.textContent = 'Can’t reach the leaderboard. Your score is still here.'
    } finally {
      if (button) button.disabled = false
    }
  }
  if (input) {
    input.value = lastName
    input.form.onsubmit = event => {
      event.preventDefault()
      const name = nickname(input.value)
      if (!name) {
        response.textContent = 'Start with a letter or number. Spaces, dots, hyphens, underscores and apostrophes are fine too.'
        input.focus()
      } else if (!button.disabled) load(name)
    }
  }
  load()
}
const actions = {
  reset() { record[record.mode] = []; record.hints = 0 },
  undo() { record[record.mode].pop() },
  back() { record.mode = 'original'; record.amendment = 0 },
  amend() { record.mode = 'review' },
  trial() { record.mode = 'trial'; record.trial = [] },
  proof: explain,
  hint() { show('Hint', `<p>${c.hints[Math.min(record.hints++, c.hints.length-1)]}</p>${record.hints === 1 ? '<button class="primary" data-do="hint">One more hint</button>' : ''}`) },
  scores: scorecard,
  help() {
    show('How to play', `
      <p>The Bureau says it can’t send you two pizzas. Fair enough. Can you get one for free?</p>
      <p>Find the loophole in each case. Then pick a rule that would stop you. You’ll see what happens to your moves under the new rule.</p>
      <p>${scoringHelp}</p>
      <p>Take as long as you like. This browser remembers your best solutions if you allow it to save data.</p>
      <details><summary>MIT License</summary><pre></pre></details>`)
    $('#details pre').textContent = license
  },
  certificate() { show('Certificate of Harmlessness', `<p class="stamp">All four cases closed</p><p>You’ve put the money back, saved Earth and returned six towels. Nobody’s asked for the pizza back.</p><p>${cases.map((g,i) => `${g.label}: ${records[i].best} moves`).join(' · ')}</p><p>Keep this certificate somewhere safe. We’re not allowed to issue a second one.</p><button class="primary" data-do="scores">Back to scores</button>`) }
}
document.addEventListener('click', event => {
  const button = event.target.closest('button')
  if (!button || button.disabled) return
  const {move, rewind, choice, do: action} = button.dataset
  const log = record[record.mode]
  if (move != null) {
    if (!play(log, Number(move))) {
      $('#notice').textContent = c.id === 'bank' ? 'Those accounts already match. Pick another pair.' : `Change just one letter of ${position(log).view.names.at(-1)}.`
      return
    }
  } else if (rewind != null) log.length = Number(rewind)
  else if (choice) record.amendment = Number(choice)
  else if (action) {
    actions[action]()
    if ($('dialog').open) return
  } else return
  render()
  if (action === 'amend') $('#repairTitle').focus()
  if (action === 'trial' || action === 'back') $('#desk').scrollIntoView({block:'nearest'})
  const focus = choice ? $(`[data-choice="${choice}"]`) : move != null ? $(`[data-move="${move}"]:enabled`) || $('[data-move]:enabled') : null
  if (!event.detail) focus?.focus({preventScroll:true})
  if (choice) $('#report').scrollIntoView({block:'nearest'})
  else if (move != null && !$('#result').hidden) {
    $('#result').scrollIntoView({block:'nearest'})
    if (!event.detail) $('#result button').focus()
  }
})
window.addEventListener('hashchange', openCase)
openCase()
