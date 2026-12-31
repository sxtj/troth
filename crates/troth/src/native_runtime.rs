//! What every native program needs. `native.rs` puts this text in front of the functions of a program, so it isn't a
//! module of the compiler. Nothing here is proved. The meaning that it has to have is in `formal/Troth/Semantics.lean`.

use std::fmt::{self, Display};
use std::fs::File;
use std::io::{self, ErrorKind, Read, Write};
use std::ops::Deref;
use std::os::fd::AsFd;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    Overflow,
    DivZero,
    Bounds,
    Assert,
    NoReturn,
    /// Out of memory or stack. The semantics has no such outcome.
    Resource,
}

pub type Run<T> = Result<T, Stop>;

impl Display for Stop {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            Stop::Overflow => "overflow",
            Stop::DivZero => "div-zero",
            Stop::Bounds => "bounds",
            Stop::Assert => "assert",
            Stop::NoReturn => "no-return",
            Stop::Resource => "resource",
        })
    }
}

// Integers. `native.rs` picks a type `W` that has room for both operands and for `lo..=hi`, so a result that isn't a `W`
// isn't in that range either.

pub trait Word: Copy + PartialOrd + Default {
    fn add(self, b: Self) -> Option<Self>;
    fn sub(self, b: Self) -> Option<Self>;
    fn mul(self, b: Self) -> Option<Self>;
    fn div(self, b: Self) -> Option<Self>;
    fn rem(self, b: Self) -> Option<Self>;
}

macro_rules! words {
    ($($w:ty)*) => {$(
        impl Word for $w {
            fn add(self, b: Self) -> Option<Self> { self.checked_add(b) }
            fn sub(self, b: Self) -> Option<Self> { self.checked_sub(b) }
            fn mul(self, b: Self) -> Option<Self> { self.checked_mul(b) }
            fn div(self, b: Self) -> Option<Self> { self.checked_div(b) }
            fn rem(self, b: Self) -> Option<Self> { self.checked_rem(b) }
        }
    )*};
}
words!(i64 u64 i128);

pub fn fit<W: Word>(n: W, lo: W, hi: W) -> Run<W> {
    if lo <= n && n <= hi { Ok(n) } else { Err(Stop::Overflow) }
}

fn exact<W: Word>(n: Option<W>, lo: W, hi: W) -> Run<W> {
    fit(n.ok_or(Stop::Overflow)?, lo, hi)
}

pub fn add<W: Word>(a: W, b: W, lo: W, hi: W) -> Run<W> {
    exact(a.add(b), lo, hi)
}

pub fn sub<W: Word>(a: W, b: W, lo: W, hi: W) -> Run<W> {
    exact(a.sub(b), lo, hi)
}

pub fn mul<W: Word>(a: W, b: W, lo: W, hi: W) -> Run<W> {
    exact(a.mul(b), lo, hi)
}

pub fn div<W: Word>(a: W, b: W, lo: W, hi: W) -> Run<W> {
    if b == W::default() { Err(Stop::DivZero) } else { exact(a.div(b), lo, hi) }
}

/// The quotient has to be in the range too, as in `MIN % -1`.
pub fn rem<W: Word>(a: W, b: W, lo: W, hi: W) -> Run<W> {
    div(a, b, lo, hi)?;
    exact(a.rem(b), lo, hi)
}

// Memory. Only one thread runs the program, so these don't need to be exact between threads.

static USED: AtomicUsize = AtomicUsize::new(0);
static LIMIT: AtomicUsize = AtomicUsize::new(usize::MAX);
/// The lowest address of the stack that a call may start at.
static FLOOR: AtomicUsize = AtomicUsize::new(0);

const STACK: usize = 256 << 20;
/// More than two functions need. Those that call nothing don't look.
const MARGIN: usize = 16 << 20;

/// Counts bytes before they are allocated. macOS and Linux promise more memory than there is, so asking them doesn't help.
fn reserve(bytes: Option<usize>) -> Run<()> {
    let used = bytes.and_then(|n| USED.load(Relaxed).checked_add(n)).ok_or(Stop::Resource)?;
    // The second is the most that one allocation can have.
    if used > LIMIT.load(Relaxed).min(isize::MAX as usize) {
        return Err(Stop::Resource);
    }
    USED.store(used, Relaxed);
    Ok(())
}

/// At the start of every function that calls another one.
pub fn enter() -> Run<()> {
    let here = 0u8;
    if (std::hint::black_box(&raw const here) as usize) < FLOOR.load(Relaxed) {
        Err(Stop::Resource)
    } else {
        Ok(())
    }
}

/// An array with one owner, for programs that never copy it. A function that only looks at one gets `&[T]` instead.
pub struct Arr<T>(Vec<T>);

impl<T> Default for Arr<T> {
    fn default() -> Self {
        Arr(vec![])
    }
}

impl<T> Deref for Arr<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.0
    }
}

impl<T> Drop for Arr<T> {
    fn drop(&mut self) {
        USED.store(USED.load(Relaxed) - size_of_val(&**self), Relaxed);
    }
}

impl<T: Copy> Arr<T> {
    fn copy(items: &[T]) -> Run<Self> {
        reserve(Some(size_of_val(items)))?;
        Ok(Arr(items.to_vec()))
    }

    pub fn fill<I>(e: T, n: I) -> Run<Self>
    where
        usize: TryFrom<I>,
    {
        let n = usize::try_from(n).map_err(|_| Stop::Resource)?;
        reserve(n.checked_mul(size_of::<T>()))?;
        Ok(Arr(vec![e; n]))
    }

    pub fn put<I>(&mut self, i: I, e: T) -> Run<()>
    where
        usize: TryFrom<I>,
    {
        *usize::try_from(i).ok().and_then(|i| self.0.get_mut(i)).ok_or(Stop::Bounds)? = e;
        Ok(())
    }
}

/// An array for programs that copy it somewhere. A copy has the same elements, until one of the owners changes them. `None` is empty.
pub struct Shared<T>(Option<Rc<Arr<T>>>);

impl<T> Default for Shared<T> {
    fn default() -> Self {
        Shared(None)
    }
}

impl<T> Clone for Shared<T> {
    fn clone(&self) -> Self {
        Shared(self.0.clone())
    }
}

impl<T> From<Arr<T>> for Shared<T> {
    fn from(a: Arr<T>) -> Self {
        Shared(Some(Rc::new(a)))
    }
}

impl<T> Deref for Shared<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.0.as_deref().map_or(&[], |a| a)
    }
}

impl<T: Copy> Shared<T> {
    pub fn fill<I>(e: T, n: I) -> Run<Self>
    where
        usize: TryFrom<I>,
    {
        Arr::fill(e, n).map(Self::from)
    }

    pub fn put<I>(&mut self, i: I, e: T) -> Run<()>
    where
        usize: TryFrom<I>,
    {
        let i = usize::try_from(i).ok().filter(|i| *i < self.len()).ok_or(Stop::Bounds)?;
        let a = self.0.as_mut().ok_or(Stop::Bounds)?;
        if Rc::get_mut(a).is_none() {
            *a = Rc::new(Arr::copy(a)?);
        }
        Rc::get_mut(a).expect("it has no other owner").0[i] = e;
        Ok(())
    }
}

/// What each kind of array can do, also a borrowed one.
pub trait Items<T> {
    fn at<I>(&self, i: I) -> Run<T>
    where
        usize: TryFrom<I>;
}

impl<T: Copy> Items<T> for [T] {
    fn at<I>(&self, i: I) -> Run<T>
    where
        usize: TryFrom<I>,
    {
        usize::try_from(i).ok().and_then(|i| self.get(i)).copied().ok_or(Stop::Bounds)
    }
}

// Arguments and results.

#[derive(Clone, Debug, PartialEq)]
pub enum Val {
    Int(i128),
    Arr(Vec<i128>),
}

impl Val {
    pub fn int(&self) -> i128 {
        let Val::Int(n) = self else { panic!("an array for an integer") };
        *n
    }

    pub fn ints(&self) -> &[i128] {
        let Val::Arr(ns) = self else { panic!("an integer for an array") };
        ns
    }

    /// Element `i` of an array.
    pub fn at(&self, i: usize) -> Val {
        Val::Int(self.ints()[i])
    }

    pub fn arr<T: TryFrom<i128>>(&self) -> Run<Arr<T>> {
        reserve(self.ints().len().checked_mul(size_of::<T>()))?;
        let item = |n: &i128| T::try_from(*n).ok().expect("it has the type of the parameter");
        Ok(Arr(self.ints().iter().map(item).collect()))
    }

    pub fn of<T: Copy + Into<i128>>(a: &[T]) -> Run<Val> {
        reserve(a.len().checked_mul(size_of::<i128>()))?;
        Ok(Val::Arr(a.iter().map(|n| (*n).into()).collect()))
    }

    /// Writes it as `troth run` prints it. Takes no memory, because nothing would count that.
    pub fn show(&self, is_bool: bool, out: &mut dyn Write) -> std::io::Result<()> {
        let one = |n: &i128, out: &mut dyn Write| {
            if is_bool { write!(out, "{}", *n != 0) } else { write!(out, "{n}") }
        };
        let ns = match self {
            Val::Int(n) => return one(n, out),
            Val::Arr(ns) => ns,
        };
        write!(out, "[")?;
        for (i, n) in ns.iter().enumerate() {
            write!(out, "{}", if i > 0 { ", " } else { "" })?;
            one(n, out)?;
        }
        write!(out, "]")
    }
}

/// As in the source: `0x` and `_` are allowed, and a plus sign isn't.
fn number(text: &str) -> Option<i128> {
    let (minus, word) = text.strip_prefix('-').map_or((false, text), |rest| (true, rest.trim_start()));
    let (digits, radix) = word.strip_prefix("0x").map_or((word, 10), |hex| (hex, 16));
    let digits = Some(digits).filter(|_| word.starts_with(|c: char| c.is_ascii_digit()))?.replace('_', "");
    let n = Some(digits).filter(|d| d.chars().all(|c| c.is_digit(radix)))?;
    let n = i128::from_str_radix(&n, radix).ok()?;
    Some(if minus { -n } else { n })
}

/// The type of a parameter of `main`.
pub struct Param {
    pub lo: i128,
    pub hi: i128,
    pub is_bool: bool,
    pub is_array: bool,
}

impl Param {
    fn read(&self, text: &str) -> Option<Val> {
        let one = |s: &str| match s.trim() {
            "true" if self.is_bool => Some(1),
            "false" if self.is_bool => Some(0),
            _ if self.is_bool => None,
            s => number(s).filter(|n| self.lo <= *n && *n <= self.hi),
        };
        if !self.is_array {
            return one(text).map(Val::Int);
        }
        let items = text.trim().strip_prefix('[')?.strip_suffix(']')?;
        if items.trim().is_empty() {
            return Some(Val::Arr(vec![]));
        }
        items.split(',').map(one).collect::<Option<_>>().map(Val::Arr)
    }
}

/// Runs `f` on a large stack of a known size, with at most `limit` bytes in arrays.
pub fn on_stack<T: Send>(limit: usize, f: impl FnOnce() -> T + Send) -> std::thread::Result<T> {
    LIMIT.store(limit, Relaxed);
    let run = || {
        let top = 0u8;
        FLOOR.store((&raw const top as usize).saturating_sub(STACK - MARGIN), Relaxed);
        f()
    };
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(s, run)
            .expect("can't start a thread")
            .join()
    })
}

// `io::stdin` and `io::stdout` hide the error if a program can't use them at all, as after `< in 1< in`. Files don't.

fn stdin() -> io::Result<File> {
    Ok(File::from(io::stdin().as_fd().try_clone_to_owned()?))
}

fn stdout() -> io::Result<File> {
    Ok(File::from(io::stdout().as_fd().try_clone_to_owned()?))
}

/// Prints the result of `main`.
pub fn print(results: &[Val], show: fn(&[Val], &mut dyn Write) -> io::Result<()>) -> io::Result<()> {
    let mut out = io::BufWriter::new(stdout()?);
    show(results, &mut out)?;
    writeln!(out)?;
    out.flush()
}

/// What there is to read now, at most 64 kB. Empty at the end of the input.
pub fn read() -> Run<io::Result<Arr<u8>>> {
    let mut chunk = [0; 1 << 16];
    loop {
        match stdin().and_then(|mut file| file.read(&mut chunk)) {
            Ok(n) => return Ok(Ok(Arr::copy(&chunk[..n])?)),
            Err(e) if e.kind() == ErrorKind::Interrupted => {}
            Err(e) => return Ok(Err(e)),
        }
    }
}

pub fn write(bytes: &[u8]) -> io::Result<()> {
    stdout()?.write_all(bytes)
}

/// The program itself. `run` gets the arguments and prints what comes out.
pub fn start(params: &[Param], run: fn(&[Val]) -> Run<io::Result<()>>) -> std::process::ExitCode {
    let fail = |code: u8, message: String| {
        eprintln!("{message}");
        std::process::ExitCode::from(code)
    };
    let limit = match std::env::var("TROTH_MEMORY_MB") {
        Err(std::env::VarError::NotPresent) => 4 << 30,
        Ok(s) if s.parse().is_ok_and(|n: usize| (1..1 << 40).contains(&n)) => {
            s.parse::<usize>().unwrap() << 20
        }
        _ => return fail(2, "TROTH_MEMORY_MB must be a whole number above zero".into()),
    };
    let args = std::env::args_os().skip(1).map(|a| a.into_string());
    let Ok(args) = args.collect::<Result<Vec<String>, _>>() else {
        return fail(2, "an argument isn't text".into());
    };
    if args.len() != params.len() {
        return fail(2, format!("this program takes {} arguments, not {}", params.len(), args.len()));
    }
    let mut values = vec![];
    for (text, param) in args.iter().zip(params) {
        let Param { lo, hi, is_bool, is_array } = param;
        let Some(v) = param.read(text) else {
            let one =
                if *is_bool { "`true` or `false`".into() } else { format!("a number from {lo} to {hi}") };
            let want = if *is_array {
                format!("an array such as `[1,2]`, where each element is {one}")
            } else {
                one
            };
            return fail(2, format!("{text:?} isn't {want}"));
        };
        values.push(v);
    }
    match on_stack(limit, || run(&values)) {
        Ok(Ok(Ok(()))) => std::process::ExitCode::SUCCESS,
        Ok(Ok(Err(e))) => fail(2, format!("can't read the input or write the output: {e}")),
        Ok(Err(Stop::Resource)) => fail(3, "out of memory or stack".into()),
        Ok(Err(fault)) => fail(1, format!("fault: {fault}")),
        // Rust has printed why.
        Err(_) => fail(101, "this is a bug in troth".into()),
    }
}
