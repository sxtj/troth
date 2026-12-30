//! What every native program needs. `native.rs` puts this text in front of the functions of a program, so it isn't a
//! module of the compiler. Nothing here is proved. The meaning that it has to have is in `formal/Troth/Semantics.lean`.

use std::fmt::{self, Display};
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
/// More than one function needs.
const MARGIN: usize = 16 << 20;

/// Counts bytes before they are allocated. macOS and Linux promise more memory than there is, so asking them doesn't help.
fn reserve(bytes: Option<usize>) -> Run<()> {
    let used = bytes.and_then(|n| USED.load(Relaxed).checked_add(n)).ok_or(Stop::Resource)?;
    if used > LIMIT.load(Relaxed) {
        return Err(Stop::Resource);
    }
    USED.store(used, Relaxed);
    Ok(())
}

/// At the start of every function.
pub fn enter() -> Run<()> {
    let here = 0u8;
    if (std::hint::black_box(&raw const here) as usize) < FLOOR.load(Relaxed) {
        Err(Stop::Resource)
    } else {
        Ok(())
    }
}

/// An array. Copying one shares it until one of the owners changes it. `None` is empty.
pub struct Arr<T>(Option<Rc<[T]>>);

impl<T> Default for Arr<T> {
    fn default() -> Self {
        Arr(None)
    }
}

impl<T> Clone for Arr<T> {
    fn clone(&self) -> Self {
        Arr(self.0.clone())
    }
}

impl<T> Drop for Arr<T> {
    fn drop(&mut self) {
        if let Some(items) = &self.0
            && Rc::strong_count(items) == 1
        {
            USED.store(USED.load(Relaxed) - size_of_val(&**items), Relaxed);
        }
    }
}

impl<T: Copy> Arr<T> {
    pub fn fill<I>(e: T, n: I) -> Run<Self>
    where
        usize: TryFrom<I>,
    {
        let n = usize::try_from(n).map_err(|_| Stop::Resource)?;
        reserve(n.checked_mul(size_of::<T>()))?;
        Ok(Arr(Some(std::iter::repeat_n(e, n).collect())))
    }

    pub fn items(&self) -> &[T] {
        self.0.as_deref().unwrap_or(&[])
    }

    pub fn len(&self) -> usize {
        self.items().len()
    }

    pub fn at<I>(&self, i: I) -> Run<T>
    where
        usize: TryFrom<I>,
    {
        usize::try_from(i).ok().and_then(|i| self.items().get(i)).copied().ok_or(Stop::Bounds)
    }

    pub fn put<I>(&mut self, i: I, e: T) -> Run<()>
    where
        usize: TryFrom<I>,
    {
        let i = usize::try_from(i).ok().filter(|i| *i < self.len()).ok_or(Stop::Bounds)?;
        if self.0.as_mut().and_then(Rc::get_mut).is_none() {
            reserve(Some(size_of_val(self.items())))?;
            *self = Arr(Some(self.items().into()));
        }
        let items = self.0.as_mut().and_then(Rc::get_mut);
        items.expect("it has no other owner")[i] = e;
        Ok(())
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

    pub fn arr<T: TryFrom<i128>>(&self) -> Run<Arr<T>> {
        reserve(self.ints().len().checked_mul(size_of::<T>()))?;
        let item = |n: &i128| T::try_from(*n).ok().expect("it has the type of the parameter");
        Ok(Arr(Some(self.ints().iter().map(item).collect())))
    }

    pub fn of<T: Copy + Into<i128>>(a: &Arr<T>) -> Run<Val> {
        reserve(a.len().checked_mul(size_of::<i128>()))?;
        Ok(Val::Arr(a.items().iter().map(|n| (*n).into()).collect()))
    }

    /// As `troth run` prints it.
    pub fn show(&self, is_bool: bool) -> String {
        let one = |n: &i128| if is_bool { (*n != 0).to_string() } else { n.to_string() };
        match self {
            Val::Int(n) => one(n),
            Val::Arr(ns) => format!("[{}]", ns.iter().map(one).collect::<Vec<_>>().join(", ")),
        }
    }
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
            s => s.parse().ok().filter(|n| self.lo <= *n && *n <= self.hi),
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

/// The program itself. `call(0, ..)` is `main`.
pub fn start(
    params: &[Param],
    call: fn(usize, &[Val]) -> Run<Vec<Val>>,
    show: fn(&[Val]) -> String,
) -> std::process::ExitCode {
    let fail = |code: u8, message: String| {
        eprintln!("{message}");
        std::process::ExitCode::from(code)
    };
    let limit = match std::env::var("TROTH_MEMORY_MB").map_or(Ok(4 << 10), |s| s.parse::<usize>()) {
        Ok(mb) => mb.saturating_mul(1 << 20),
        Err(_) => return fail(2, "TROTH_MEMORY_MB must be a whole number".into()),
    };
    let args: Vec<String> = std::env::args().skip(1).collect();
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
    match on_stack(limit, || call(0, &values).map(|results| show(&results))) {
        Ok(Ok(text)) => {
            use std::io::Write;
            match writeln!(std::io::stdout(), "{text}") {
                Ok(()) => std::process::ExitCode::SUCCESS,
                Err(e) => fail(2, format!("can't write the result: {e}")),
            }
        }
        Ok(Err(Stop::Resource)) => fail(3, "out of memory or stack".into()),
        Ok(Err(fault)) => fail(1, format!("fault: {fault}")),
        // Rust has printed why.
        Err(_) => fail(101, "this is a bug in troth".into()),
    }
}
