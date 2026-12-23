'use strict'
const $ = selector => document.querySelector(selector)
const { games, lean, license } = JSON.parse($('#rules').textContent)
const icon = name => `<svg aria-hidden="true"><use href="#${name}"/></svg>`
const cases = [
  {
    id: 'restaurant', label: 'Pizza',
    reason: 'Two boxes start unticked: delivered and refunded. Each desk can tick its own box only once. Nothing makes the desks share a box.',
    story: 'The universe ends in 42 seconds. Your pizza arrives in 45. Management has offered you a refund. Nobody has told the driver.',
    goal: 'Get the pizza and your money back.',
    how: 'Tap the four slips in the order you want them processed. Each slip goes through once.',
    hints: ['The driver needs a pizza before the order is cancelled.', 'Dispatch first. Leave delivery until the accounts department has finished.'],
    punch: 'Both promises kept. Lunch was free.',
    why: 'The cashier checked for delivery. The driver never checked for a refund.',
    proof: 'Once a refund goes out, the driver comes back empty-handed. A cancelled order cannot dispatch a second driver.',
    failed: 'The driver was out. The cashier was delighted to confirm it.',
    board(row, log) {
      const slots = this.moves.map((_, i) => {
        const slip = log[i]
        if (!slip) return `<div class="slot ${i === log.length ? 'current' : ''}"><small>${i + 1}</small></div>`
        const label = this.moves[slip.move]
        return `<button class="slot ${slip.changed ? 'filed' : 'void'}" data-rewind="${i}" aria-label="Undo from ${label}"><small>${i + 1}</small>${label}<em>${slip.changed ? 'Filed' : 'Ignored'}</em></button>`
      }).join('')
      return `<div class="slips">${this.moves.map((m, i) => `<button data-move="${i}" ${log.some(x => x.move === i) ? 'disabled' : ''}>${icon(m.toLowerCase())}${m}</button>`).join('')}</div><div class="timeline">${slots}</div>`
    },
    status([out, cancelled, pizzas, refunds]) {
      return [pizzas ? 'Pizza delivered' : out ? (cancelled ? 'Cancelled, driver en route' : 'Driver en route') : cancelled ? 'Order cancelled' : 'In the kitchen', refunds ? 'Refund paid' : 'No refund'].join(' · ')
    },
    note(log) {
      if (log.length === 4) return 'No free lunch. Tap a numbered slip to rewind, or reset the order.'
      if (log.length && !log.at(-1).changed) return ['Nothing to deliver. The driver has not left.', 'No refund. Cancel before delivery.', 'The kitchen will not send a cancelled order.', 'Too late. You already have the pizza.'][log.at(-1).move]
    }
  },
  {
    id: 'bank', label: 'Bank',
    reason: 'The biggest account starts at 30. Even if you pool two lots of 30, half is still 30. Rounding a smaller share up can never take it past 30.',
    story: 'The bank has abolished fractions. It found them divisive. All rounding is now done in the customer’s favour. You are all three customers.',
    goal: 'Turn 42 credits into 43.',
    how: 'Pick a pair. The bank pools their credits, divides them equally and rounds both shares up.',
    hints: ['An odd sum has to go somewhere. Can you make just one account odd?', 'Start with B + C. Then introduce A to one of the twenties.'],
    punch: 'The bank would like its nothing back.',
    why: 'Both halves claimed the same spare credit. No single account exceeded its limit.',
    proof: 'Every split hands out two whole halves and any remaining credit exactly once. The untouched account keeps its balance.',
    failed: 'The missing credit has been promoted to a service charge. Losing money also breaks the rule.',
    board({view: balances}) {
      const accounts = ['A','B','C'].map((m, i) => `<div class="account"><small>Account ${m}</small><div class="coins" style="--n:${balances[i]}"></div><strong>${balances[i]}</strong></div>`)
      return `<div class="vault">${accounts.join('')}</div><div class="pairs">${this.moves.map((m, i) => `<button data-move="${i}">${m}</button>`).join('')}</div>`
    },
    status(s) { return `${s[0]} + ${s[1]} + ${s[2]} = ${s[3]} credits` },
    note(log) { if (log.length && !log.at(-1).changed) return 'Those two accounts were already equal. The bank has charged you one move.' }
  },
  {
    id: 'earth', label: 'Earth',
    reason: 'The clerk checks all five boxes before approving a form. If a single day differs from the pattern, the form goes back.',
    story: 'Earth is in the way of a perfectly good roundabout. Demolition requires three signatures. You have one stamp, faulty carbon paper and a small time machine.',
    goal: 'Sign Monday, Wednesday and Friday. Leave the other days blank.',
    how: 'Stamp a day to flip it and its immediate neighbours. A second impression erases the first.',
    hints: ['The week has edges. Monday does not touch Friday.', 'Try stamping Monday. You can erase Tuesday without stamping it directly.'],
    punch: 'Earth has been filed under “formerly”.',
    why: 'Three dates looked very convincing. All three bore your signature.',
    proof: 'Three copies of one signature cannot supply three distinct signers. A permit with the right dates and three different people still qualifies.',
    failed: 'The signatures match perfectly. Carbon paper is exceptionally good at that.',
    board({view}) {
      return `<div class="permit">${this.moves.map((m, i) => `<button data-move="${i}" aria-pressed="${view[i]}">${m}<span class="box">${view[i] ? '<b>ME</b>' : ''}</span><small>${i % 2 ? 'Blank' : 'Sign'}</small></button>`).join('')}</div>`
    },
    status(view) { return `${view.slice(0,5).filter(Boolean).length} signed · ${view[6] ? 'Demolition approved' : view[5] ? 'One signer. Refused.' : 'Earth still here'}` }
  },
  {
    id: 'towels', label: 'Towels',
    reason: 'Each visit crosses a name off the list before handing out a towel. No move puts a crossed-out name back.',
    story: 'One free towel per name. The passport office next door corrects one spelling mistake per visit. There is no charge for introducing another.',
    goal: 'Visit all seven names and collect seven towels.',
    how: 'Start as JOE with one towel. Change just one letter at a time. Never use a name twice.',
    hints: ['Save ROY for last. Only one other name is close enough.', 'At JON, visit JAN before anyone whose name starts with D or R.'],
    punch: 'You are now individually quite a large laundry.',
    why: 'Seven valid names. Seven towels. One increasingly warm traveller.',
    proof: 'The traveller already owns a towel. Changing a letter changes the passport, not the person holding it.',
    failed: 'You ran out of initials rather later than you ran out of people.',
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
  return { original: [], trial: [], mode: 'original', hints: 0, best, closed: !!best && saved.closed === true, amendment: 0 }
})
let index, c, record
function save() {
  const {best, closed} = record
  try { localStorage.setItem('bureau.' + c.id, JSON.stringify({best, closed})) } catch {}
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
  if (row === before && c.id === 'towels') return false
  log.push({move, changed: row !== before, row})
  return true
}
function navigation() {
  $('nav').innerHTML = cases.map(({id, label}, i) => `<a href="#${id}" ${i === index ? 'aria-current="page"' : ''}><small>0${i+1}</small>${label}${records[i].closed ? '<span aria-label="closed">✓</span>' : ''}</a>`).join('')
  const closed = records.filter(r => r.closed).length
  $('#progress').innerHTML = closed === 4 ? '<button data-do="certificate">Certificate</button>' : `${closed} / 4 closed`
}
function openCase() {
  index = Math.max(0, cases.findIndex(g => '#' + g.id === location.hash))
  c = cases[index]
  record = records[index]
  document.title = `${c.title} · Provably Harmless`
  navigation()
  $('#file').textContent = `Case file 0${index+1} / 04`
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
  $('#goal').textContent = trial ? 'Try to break the new rule.' : c.goal
  $('#how').textContent = trial ? c.wanted : c.how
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
  const stuck = row.next.every(i => edition().rows[i] === row)
  const message = row.won ? '' : trial ? (n ? 'Rule holds.' : '') : c.note?.(log) || (stuck ? 'A dead end. Undo a move to try another route.' : '')
  $('#notice').innerHTML = `<b>${c.status(row.view)}</b>${message ? `<span>${message}</span>` : ''}`
  $('#result').hidden = !row.won
  if (!row.won) return
  $('#result').innerHTML = `<div><small>Loophole found</small><h3>${c.punch}</h3><p>${c.why}</p></div><button class="primary" data-do="amend">Amend the rule ${icon('arrow')}</button>`
}
function amend() {
  $('#wanted').textContent = c.wanted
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
  if (holds) {
    record.closed = true
    save()
    navigation()
  }
  const steps = log.map(({move, row}, i) => {
    const changed = c.status(filed[i].row.view) !== c.status(row.view)
    return `<li ${changed ? 'class="different"' : ''}><b>${i+1}. ${c.moves[move]}</b><span>${changed ? `<del>${c.status(filed[i].row.view)}</del> ` : ''}${c.status(row.view)}</span></li>`
  })
  const next = records.findIndex(r => !r.closed)
  if (holds) $('#promise').textContent = c.wanted
  const advance = next < 0 ? '<button data-do="certificate" class="primary">Collect certificate</button>' :
    `<a class="primary" href="#${cases[next].id}">Next: ${cases[next].label} ${icon('arrow')}</a>`
  $('#report').innerHTML = `
    <div class="verdict ${holds ? 'passed' : ''}"><small>${holds ? 'Case closed' : 'Still broken'}</small><p>${holds ? c.proof : c.failed}</p></div>
    <h3>Your moves under the new rule</h3><ol>${steps.join('')}</ol>
    ${holds ? `<p class="proof-note">Lean proved this for every sequence of moves. The browser also checked all ${rows.length} reachable positions.</p>
    <div class="finish"><button data-do="trial">Try to break the fix</button>${advance}</div>` : '<p class="proof-note">Try the other amendment.</p>'}`
}
function show(title, content) {
  $('#details').innerHTML = `<h2 id="dialogTitle">${title}</h2>${content}`
  $('dialog').showModal()
}
function explain() {
  const {text, rows} = edition()
  const holds = rows.every(r => !r.harm)
  show(holds ? 'Two promises proved' : 'What did Lean prove?', `
    <p><b>${c.promise}</b></p><p>${c.reason}</p>
    ${holds ? `<p><b>${c.wanted}</b></p><p>${c.proof}</p>` : ''}
    <p><b>Rule in play</b><br>${text}</p>
    <p>Lean ${lean} checked the promise for every sequence of moves, even ones you repeat.</p>
    <p>This page plays the exported model: ${rows.length} reachable positions, ${c.moves.length} moves each. The proof covers those rules, not this browser or real life.</p>
    <p>Rebuild with <code>lake exe bureau</code> in <a href="https://github.com/bob-collective/provably-harmless" target="_blank" rel="noopener noreferrer">the repository</a>. <a href="https://github.com/bob-collective/provably-harmless/blob/main/Bureau.md" target="_blank" rel="noopener noreferrer">Read the rulebook</a>.</p>`)
}
const actions = {
  reset() { record[record.mode] = []; record.hints = 0 },
  undo() { record[record.mode].pop() },
  back() { record.mode = 'original'; record.amendment = 0 },
  amend() { record.mode = 'review' },
  trial() { record.mode = 'trial'; record.trial = [] },
  proof: explain,
  hint() { show('A small indiscretion', `<p>${c.hints[Math.min(record.hints++, c.hints.length-1)]}</p>${record.hints === 1 ? '<button class="primary" data-do="hint">A bigger hint</button>' : ''}`) },
  help() {
    show('How to play', `
      <p>The Bureau has proved four perfectly true statements. Unfortunately, it forgot to check whether they were useful.</p>
      <p><b>1. Find a loophole.</b> Undo as often as you like. A hint is not a criminal offence in this jurisdiction.</p>
      <p><b>2. Fix one sentence.</b> We replay your exact moves. Then you can try to break the fix yourself.</p>
      <p><b>3. Close all four files.</b> Best scores and closed cases stay in this browser when local storage is available. Nothing is timed.</p>
      <details><summary>MIT License</summary><pre></pre></details>`)
    $('#details pre').textContent = license
  },
  certificate() { show('Certificate of Harmlessness', `<p class="stamp">All four cases closed</p><p>The Bureau hereby certifies that the bearer has found four entirely legal ways of behaving appallingly, and has since made them impossible.</p><p>${cases.map((g,i) => `${g.label}: ${records[i].best} moves`).join(' · ')}</p><p>Valid throughout the known universe, except at the issuing office.</p>`) }
}
document.addEventListener('click', event => {
  const button = event.target.closest('button')
  if (!button || button.disabled) return
  const {move, rewind, choice, do: action} = button.dataset
  const log = record[record.mode]
  if (move != null) {
    if (!play(log, Number(move))) {
      $('#notice').textContent = `Change one letter of ${position(log).view.names.at(-1)}. That changes more than one.`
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
