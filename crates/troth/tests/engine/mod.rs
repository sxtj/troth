//! A second matching engine, to compare `examples/loops/matching.troth` with. It was written from the description in
//! docs/design/MATCHING_ENGINE.md, without looking at the program. It has to be simple, not fast.

use std::cmp::Reverse;

/// The largest number in a line, and also how many numbers for orders there are.
const MAX: u64 = 1_000_000_000_000_000;
/// How many orders can wait on one side.
const FULL: usize = 100;

/// An order that waits in the book.
struct Order {
    buy: bool,
    number: u64,
    price: u64,
    quantity: u64,
}

enum Message {
    New { buy: bool, price: u64, quantity: u64 },
    Cancel { number: u64 },
}

/// What the engine answers to all of `input`.
pub fn engine(input: &[u8]) -> Vec<u8> {
    let mut book: Vec<Order> = Vec::new();
    let mut last_number = 0;
    let mut out = String::new();

    let mut lines: Vec<&[u8]> = input.split(|&b| b == b'\n').collect();
    lines.pop(); // what comes after the last line feed isn't a line

    for line in lines {
        let line = line.strip_suffix(b"\r").unwrap_or(line);
        if line.is_empty() {
            continue;
        }
        match parse(line) {
            Some(Message::New { buy, price, quantity }) if last_number < MAX => {
                last_number += 1;
                new_order(&mut book, Order { buy, number: last_number, price, quantity }, &mut out);
            }
            Some(Message::Cancel { number }) => match book.iter().position(|o| o.number == number) {
                Some(i) => out += &format!("C {}\n", book.remove(i).quantity),
                None => out += "E\n",
            },
            // The line makes no sense, or the numbers for orders have run out.
            _ => out += "E\n",
        }
    }
    out.into_bytes()
}

fn new_order(book: &mut Vec<Order>, mut new: Order, out: &mut String) {
    *out += &format!("A {}\n", new.number);
    while new.quantity > 0 {
        let Some(i) = best(book, &new) else { break };
        let waiting = &mut book[i];
        let traded = new.quantity.min(waiting.quantity);
        new.quantity -= traded;
        waiting.quantity -= traded;
        *out += &format!("T {} {} {}\n", waiting.number, waiting.price, traded);
        if waiting.quantity == 0 {
            book.remove(i);
        }
    }
    if new.quantity == 0 {
        return;
    }
    if book.iter().filter(|o| o.buy == new.buy).count() >= FULL {
        *out += &format!("F {}\n", new.quantity);
    } else {
        *out += &format!("R {}\n", new.quantity);
        book.push(new);
    }
}

/// Where the best order is that `new` can trade with: by price, then the lowest number, which came first.
fn best(book: &[Order], new: &Order) -> Option<usize> {
    let other_side = (0..book.len()).filter(|&i| book[i].buy != new.buy);
    if new.buy {
        other_side.filter(|&i| book[i].price <= new.price).min_by_key(|&i| (book[i].price, book[i].number))
    } else {
        other_side
            .filter(|&i| book[i].price >= new.price)
            .min_by_key(|&i| (Reverse(book[i].price), book[i].number))
    }
}

fn parse(line: &[u8]) -> Option<Message> {
    // Two spaces in a row, or one at the end, give an empty field, which isn't a number.
    let fields: Vec<&[u8]> = line.split(|&b| b == b' ').collect();
    match fields[..] {
        [b"B", price, quantity] => {
            Some(Message::New { buy: true, price: number(price)?, quantity: number(quantity)? })
        }
        [b"S", price, quantity] => {
            Some(Message::New { buy: false, price: number(price)?, quantity: number(quantity)? })
        }
        [b"C", order] => Some(Message::Cancel { number: number(order)? }),
        _ => None,
    }
}

fn number(digits: &[u8]) -> Option<u64> {
    // `parse` would also take a plus sign.
    if !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    // Nothing at all, and more than a u64 holds, are errors of `parse`.
    let n: u64 = std::str::from_utf8(digits).ok()?.parse().ok()?;
    (1..=MAX).contains(&n).then_some(n)
}
