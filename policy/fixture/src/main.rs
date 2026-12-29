//! A lending library. Each feature breaks one promise the policies make.

use std::future::Future;
use std::pin::pin;
use std::task::{Context, Poll, Waker};

const LOAN_DAYS: u64 = if cfg!(feature = "long-loans") { 60 } else { 30 };

struct Reader {
    id: u32,
    email: String,
    age: u8,
    #[cfg(feature = "second-email")]
    backup_email: String,
}

struct Request {
    address: String,
    path: String,
}

#[derive(Debug)]
enum Refused {
    TooYoung,
    TooMany { open: u64 },
}

async fn lend(reader: &Reader, book: &str, overdue_days: u64) -> Result<(), Refused> {
    let open = store::count("loans", reader.id);
    if open >= 5 {
        return Err(Refused::TooMany { open });
    }
    if !cfg!(feature = "skip-check") && is_adult_title(book) && reader.age < 18 {
        return Err(Refused::TooYoung);
    }
    if overdue_days > LOAN_DAYS {
        return Err(Refused::TooMany { open });
    }
    store::save("loans", book);
    notify(reader, format!("Enjoy {book}")).await;
    Ok(())
}

fn is_adult_title(book: &str) -> bool {
    book.starts_with("18+")
}

async fn notify(reader: &Reader, text: String) {
    mail::send(&reader.email, &text);
}

fn report(reader: &Reader, request: &Request, error: &Refused) {
    let who = Some(reader).map(|reader| describe(reader)).unwrap_or_default();
    telemetry::capture(&format!("{who} {} {error:?}", request.path));
    if cfg!(feature = "leak-address") {
        let origin = [request.address.as_str()].into_iter().map(str::to_uppercase).collect::<Vec<_>>();
        telemetry::capture(&origin.join(","));
    }
}

fn describe(reader: &Reader) -> String {
    if cfg!(feature = "leak-email") { reader.email.clone() } else { reader.id.to_string() }
}

fn main() {
    let reader = Reader { id: 7, email: "ada@example.com".into(), age: 36, #[cfg(feature = "second-email")] backup_email: String::new() };
    let request = Request { address: "192.0.2.1".into(), path: "/lend".into() };
    let mut lending = pin!(lend(&reader, "Emma", 0));
    if let Poll::Ready(Err(error)) = lending.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
        report(&reader, &request, &error);
    }
}
