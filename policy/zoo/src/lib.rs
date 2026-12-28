//! Ways for a secret to get out. A line marked `LEAK` must be reported and a line marked `SAFE` must not.
//! A missed leak is a false proof, the worst thing the extractor can do.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::future::Future;
use std::pin::Pin;
use std::sync::{Arc, Mutex, OnceLock, mpsc};

use telemetry::capture;

#[derive(Clone, Debug)]
pub struct Person {
    pub secret: String,
    pub name: String,
}

// Direct and formatted.
pub fn direct(p: &Person) {
    capture(&p.secret); // LEAK
    capture(&p.name); // SAFE
}
pub fn formatted(p: &Person) {
    let text = format!("{}!", p.secret);
    capture(&text); // LEAK
    capture(&format!("{}!", p.name)); // SAFE
}
pub fn debugged(p: &Person) {
    capture(&format!("{p:?}")); // LEAK
}

// Functions passed as values.
pub fn mapped_by_outside_function(p: Option<&Person>) {
    let loud = p.map(|p| p.secret.as_str()).map(str::to_uppercase);
    capture(&loud.unwrap_or_default()); // LEAK
}
pub fn collected(people: &[Person]) {
    let all: Vec<String> = people.iter().map(|p| p.secret.clone()).filter(|s| !s.is_empty()).collect();
    capture(&all.join(",")); // LEAK
    let names: Vec<String> = people.iter().map(|p| p.name.clone()).collect();
    capture(&names.join(",")); // SAFE
}
pub fn folded(people: &[Person]) {
    let all = people.iter().fold(String::new(), |all, p| all + &p.secret);
    capture(&all); // LEAK
}
fn describe(p: &Person) -> String {
    p.secret.to_lowercase()
}
pub fn mapped_by_own_function(p: Option<&Person>) {
    capture(&p.map(describe).unwrap_or_default()); // LEAK
}
pub fn through_function_pointer(p: &Person) {
    let f: fn(&Person) -> String = describe;
    capture(&f(p)); // LEAK
}
pub fn through_boxed_closure(p: Person) {
    let f: Box<dyn Fn() -> String> = Box::new(move || p.secret.clone());
    capture(&f()); // LEAK
}
fn apply<T, F: Fn(&T) -> String>(value: &T, f: F) -> String {
    f(value)
}
pub fn through_generic_function(p: &Person) {
    capture(&apply(p, |p| p.secret.clone())); // LEAK
}
pub fn into_generic_function(p: &Person) {
    apply(&p.secret, |s| {
        capture(s); // LEAK
        String::new()
    });
}
struct Wrapped(String);
pub fn through_constructor(p: Option<Person>) {
    if let Some(w) = p.map(|p| p.secret).map(Wrapped) {
        capture(&w.0); // LEAK
    }
}

// Mutation and shared state.
pub fn pushed(p: &Person) {
    let mut text = String::new();
    text.push_str(&p.secret);
    capture(&text); // LEAK
}
fn fill(text: &mut String, p: &Person) {
    text.push_str(&p.secret);
}
pub fn filled(p: &Person) {
    let mut text = String::new();
    fill(&mut text, p);
    capture(&text); // LEAK
}
pub fn through_reference_to_reference(p: &Person) {
    let mut text = String::new();
    let mut slot = Some(&mut text);
    if let Some(inner) = slot.as_mut() {
        inner.push_str(&p.secret);
    }
    capture(&text); // LEAK
}
pub fn shared(p: &Person) {
    let log = Arc::new(Mutex::new(Vec::new()));
    let writer = Arc::clone(&log);
    writer.lock().unwrap().push(p.secret.clone());
    let all = log.lock().unwrap().join(",");
    capture(&all); // LEAK
}
pub fn celled(p: &Person) {
    let cell = RefCell::new(String::new());
    cell.borrow_mut().push_str(&p.secret);
    capture(&cell.borrow()); // LEAK
}
static LAST: OnceLock<String> = OnceLock::new();
pub fn remember(p: &Person) {
    let _ = LAST.set(p.secret.clone());
}
pub fn recall() {
    capture(LAST.get().map_or("", |s| s)); // LEAK
}
pub fn through_map(p: &Person) {
    let mut by_name = HashMap::new();
    by_name.entry(p.name.clone()).or_insert_with(String::new).push_str(&p.secret);
    for text in by_name.values() {
        capture(text); // LEAK
    }
    let sizes: BTreeMap<usize, usize> = by_name.values().map(|v| (v.len(), 1)).collect();
    capture(&format!("{}", sizes.len())); // SAFE
}
pub fn sent(p: Person) {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || tx.send(p.secret));
    if let Ok(text) = rx.recv() {
        capture(&text); // LEAK
    }
}

// Errors.
#[derive(Debug)]
pub enum Failure {
    Rejected(String),
    Busy,
}
impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Failure::Rejected(who) => write!(f, "rejected {who}"),
            Failure::Busy => f.write_str("busy"),
        }
    }
}
fn verify(p: &Person) -> Result<u8, Failure> {
    if p.name.is_empty() { Err(Failure::Rejected(p.secret.clone())) } else { Ok(1) }
}
fn question(p: &Person) -> Result<u8, Failure> {
    let n = verify(p)?;
    Ok(n + 1)
}
pub fn failed(p: &Person) {
    if let Err(error) = question(p) {
        capture(&error.to_string()); // LEAK
    }
}
#[derive(Debug)]
pub struct Boxed(Box<dyn std::error::Error>);
impl std::error::Error for Failure {}
impl From<Failure> for Boxed {
    fn from(error: Failure) -> Self {
        Boxed(Box::new(error))
    }
}
fn convert(p: &Person) -> Result<u8, Boxed> {
    Ok(question(p)?)
}
pub fn converted(p: &Person) {
    if let Err(error) = convert(p) {
        capture(&error.0.to_string()); // LEAK
    }
}
fn load(p: &Person) -> Result<String, std::num::ParseIntError> {
    p.name.parse::<u8>()?;
    Ok(p.secret.clone())
}
pub fn unrelated_failure(p: &Person) {
    match load(p) {
        Ok(text) => capture(&text), // LEAK
        Err(error) => capture(&error.to_string()), // SAFE
    }
}

// Traits.
trait Label {
    fn label(&self) -> String;
}
impl Label for Person {
    fn label(&self) -> String {
        self.secret.clone()
    }
}
pub fn through_trait_object(p: Person) {
    let label: Box<dyn Label> = Box::new(p);
    capture(&label.label()); // LEAK
}
fn announce<T: Label>(value: &T) {
    capture(&value.label()); // LEAK
}
pub fn through_bound(p: &Person) {
    announce(p);
}
pub struct Secrets<'a>(&'a [Person]);
impl Iterator for Secrets<'_> {
    type Item = String;
    fn next(&mut self) -> Option<String> {
        let (first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(first.secret.clone())
    }
}
pub fn through_iterator(people: &[Person]) {
    for text in Secrets(people) {
        capture(&text); // LEAK
    }
}
impl From<Person> for String {
    fn from(p: Person) -> String {
        p.secret
    }
}
pub fn converted_into(p: Person) {
    let text: String = p.into();
    capture(&text); // LEAK
}

// Async.
async fn fetch(p: &Person) -> String {
    std::future::ready(p.secret.clone()).await
}
pub async fn awaited(p: &Person) {
    capture(&fetch(p).await); // LEAK
}
pub fn boxed_future<'a>(p: &'a Person) -> Pin<Box<dyn Future<Output = String> + Send + 'a>> {
    Box::pin(async move { fetch(p).await })
}
pub async fn awaited_box(p: &Person) {
    let text = boxed_future(p).await;
    capture(&text); // LEAK
}
pub async fn async_closure(p: &Person) {
    let f = async |n: u8| format!("{n}{}", p.secret);
    capture(&f(1).await); // LEAK
}
async fn retry<F, R>(f: F) -> String
where
    F: Fn() -> R,
    R: Future<Output = String>,
{
    f().await
}
pub async fn retried(p: &Person) {
    let text = retry(|| fetch(p)).await;
    capture(&text); // LEAK
}

// Data that must not be confused with its neighbours.
pub fn neighbours(p: &Person) {
    let pair = Person { secret: String::new(), name: p.name.clone() };
    capture(&pair.name); // SAFE
    capture(&p.secret.len().to_string()); // SAFE
}

// Moving things around.
pub fn written(p: &Person) {
    use std::fmt::Write;
    let mut text = String::new();
    let _ = write!(text, "{}", p.secret);
    capture(&text); // LEAK
}
pub fn taken(mut p: Person) {
    let text = std::mem::take(&mut p.secret);
    capture(&text); // LEAK
}
pub fn swapped(mut p: Person) {
    let mut text = String::new();
    std::mem::swap(&mut text, &mut p.secret);
    capture(&text); // LEAK
}
pub fn destructured(p: Person) {
    let Person { secret, name } = p;
    capture(&secret); // LEAK
    capture(&name); // SAFE
}
pub fn updated(p: &Person) {
    let q = Person { name: "x".into(), ..p.clone() };
    capture(&q.secret); // LEAK
}
pub fn indexed(p: &Person) {
    let texts = [p.name.clone(), p.secret.clone()];
    capture(&texts[1]); // LEAK
    let mut by_name = HashMap::new();
    by_name.insert("a", p.secret.clone());
    capture(&by_name["a"]); // LEAK
}
pub fn chained(p: &Person) {
    for (text, _) in std::iter::once(p.secret.as_str()).chain(["x"]).zip(0..) {
        capture(text); // LEAK
    }
}
pub fn by_character(p: &Person) {
    let text: String = p.secret.bytes().map(|b| b as char).rev().collect();
    capture(&text); // LEAK
}
pub fn captured_by_closure(people: &[Person]) {
    let mut all = String::new();
    people.iter().for_each(|p| all.push_str(&p.secret));
    capture(&all); // LEAK
}
pub fn sent_from_closure(people: &[Person]) {
    people.iter().for_each(|p| capture(&p.secret)); // LEAK
    people.iter().map(|p| &p.name).for_each(|name| capture(name)); // SAFE
}
pub fn joined(p: Person) {
    let text = std::thread::spawn(move || p.secret).join().unwrap_or_default();
    capture(&text); // LEAK
}
pub fn borrowed_or_owned(p: &Person) {
    let text = String::from_utf8_lossy(p.secret.as_bytes()).into_owned();
    capture(&text); // LEAK
}

// Functions stored in values.
pub struct Handler {
    run: Box<dyn Fn(&Person) -> String>,
}
pub fn stored_closure(p: &Person) {
    let handler = Handler { run: Box::new(|p| p.secret.clone()) };
    capture(&(handler.run)(p)); // LEAK
}
pub struct Later<F> {
    f: F,
}
impl<F: Fn() -> String> Later<F> {
    fn get(&self) -> String {
        (self.f)()
    }
}
pub fn stored_generic_closure(p: &Person) {
    let later = Later { f: || p.secret.clone() };
    capture(&later.get()); // LEAK
}

// Values inside values.
pub struct Envelope<T> {
    body: T,
}
impl<T> Envelope<T> {
    fn open(self) -> T {
        self.body
    }
}
pub fn enveloped(p: &Person) {
    let letter = Envelope { body: p.secret.clone() };
    capture(&letter.open()); // LEAK
}
pub struct Token(String);
impl std::ops::Deref for Token {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}
pub fn dereferenced(p: &Person) {
    let token = Token(p.secret.clone());
    capture(&token); // LEAK
}
pub struct Badge(Person);
impl fmt::Display for Badge {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0.secret)
    }
}
pub fn displayed(p: Person) {
    capture(&Badge(p).to_string()); // LEAK
}

// Traits that write or delegate.
trait Record {
    fn put(&mut self, text: &str);
    fn put_twice(&mut self, text: &str) {
        self.put(text);
        self.put(text);
    }
}
#[derive(Default)]
struct Buffer {
    text: String,
}
impl Record for Buffer {
    fn put(&mut self, text: &str) {
        self.text.push_str(text);
    }
}
fn record_into(record: &mut dyn Record, p: &Person) {
    record.put_twice(&p.secret);
}
pub fn recorded(p: &Person) {
    let mut buffer = Buffer::default();
    record_into(&mut buffer, p);
    capture(&buffer.text); // LEAK
}

// Errors that say too much.
pub fn error_with_context(p: &Person) {
    let result = p.name.parse::<u8>().map_err(|e| format!("{e}: {}", p.secret));
    if let Err(text) = result {
        capture(&text); // LEAK
    }
}
pub fn error_that_repeats_its_input(p: &Person) {
    if let Err(error) = p.secret.parse::<u8>() {
        capture(&error.to_string()); // LEAK
    }
}
pub fn error_from_a_closure(p: &Person) {
    let result: Result<u8, String> = Some(1).ok_or_else(|| p.secret.clone());
    if let Err(text) = result.and_then(|n| if n > 1 { Ok(n) } else { Err(p.name.clone()) }) {
        capture(&text); // LEAK
    }
}
pub fn parsed(p: &Person) {
    let text: String = p.secret.parse().unwrap_or_default();
    capture(&text); // LEAK
    let path: std::path::PathBuf = p.secret.parse().unwrap_or_default();
    capture(&path.to_string_lossy()); // LEAK
}
pub fn reinterpreted(p: &Person) {
    let text: Arc<str> = Arc::from(p.secret.as_str());
    capture(&text); // LEAK
    let bytes: Vec<u8> = p.secret.clone().into();
    capture(&String::from_utf8(bytes).unwrap_or_default()); // LEAK
    let cow: std::borrow::Cow<'_, str> = p.secret.as_str().into();
    capture(&cow); // LEAK
}

// Tuples keep their elements apart.
fn split(p: &Person) -> (String, String) {
    (p.secret.clone(), p.name.clone())
}
pub fn elements(p: &Person) {
    let (secret, name) = split(p);
    capture(&secret); // LEAK
    capture(&name); // SAFE
    let pair = (p.name.as_str(), p.secret.as_str());
    capture(pair.0); // SAFE
    capture(pair.1); // LEAK
    capture(&format!("{pair:?}")); // LEAK
}
fn try_split(p: &Person) -> Result<(String, String), Failure> {
    question(p)?;
    Ok((p.secret.clone(), p.name.clone()))
}
pub fn elements_of_result(p: &Person) -> Result<(), Failure> {
    let (secret, name) = try_split(p)?;
    capture(&secret); // LEAK
    capture(&name); // SAFE
    if let Some((name, secret)) = Some((name, secret)) {
        capture(&name); // SAFE
        capture(&secret); // LEAK
    }
    Ok(())
}
pub fn elements_collected(people: &[Person]) {
    let pairs: Vec<(String, String)> = people.iter().map(split).collect();
    // A list of pairs does not tell the elements apart.
    for (_, name) in &pairs {
        capture(name); // LEAK
    }
    let nested = ((p_name(people), 1), 2);
    let ((name, _), _) = nested;
    capture(&name); // SAFE
}
fn p_name(people: &[Person]) -> String {
    people[0].name.clone()
}
pub fn two_arguments(p: &Person) {
    let show = |name: &str, secret: &str| {
        capture(name); // SAFE
        capture(secret); // LEAK
    };
    show(&p.name, &p.secret);
}
pub fn answers_do_not_become_questions(p: &Person) {
    let _ = [1u8].iter().map(|n| (*n, p.secret.clone())).filter(|(n, _)| {
        capture(&n.to_string()); // LEAK
        true
    });
}
pub fn error_handlers_do_not_see_successes(p: &Person) {
    let good: Result<String, u8> = Ok(p.secret.clone());
    let _ = good.map_err(|code| capture(&code.to_string())); // SAFE
    let bad: Result<u8, String> = Err(p.secret.clone());
    let _ = bad.map_err(|text| capture(&text)); // LEAK
    let lengths = [p.secret.clone()].into_iter().map(|s| s.is_empty()).map(|empty| capture(&empty.to_string())); // SAFE
    lengths.for_each(drop);
    let _ = [p.secret.clone()].iter().map(|s| s.trim()).map(|s| capture(s)).count(); // LEAK
}
pub struct Row {
    id: i64,
    secret_note: String,
}
pub fn found_by_number(p: &Person, r: &Row) {
    let r = Row { id: r.id, secret_note: p.secret.clone() };
    let id = Some(&r).map(|r| r.id).unwrap_or_default();
    capture(&id.to_string()); // SAFE
    capture(&r.secret_note); // LEAK
}
