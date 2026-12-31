//! Limits on memory and time, for `trothck` and for `troth` itself, and a watcher that stops `trothck` when `troth` is
//! killed.

use std::io::{self, Read, Write};
use std::mem::take;
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Output, Stdio};
use std::sync::{Mutex, PoisonError, mpsc};
use std::time::{Duration, Instant};

/// How often memory and time are looked at.
pub const INTERVAL: Duration = Duration::from_millis(200);

#[derive(Clone, Copy)]
pub struct Limits {
    /// Bytes that one process may use.
    pub memory: u64,
    /// For one run of `trothck`.
    pub time: Duration,
}

impl Limits {
    /// `$TROTH_MEMORY_MB` and `$TROTH_SECONDS`, or 4 GB and 10 minutes. A program can make `trothck` use more
    /// memory than the computer has.
    pub fn from_env() -> Result<Limits, String> {
        let number = |name: &str, default: u64| match std::env::var(name) {
            Err(std::env::VarError::NotPresent) => Ok(default),
            Ok(s) if s.parse().is_ok_and(|n: u64| (1..1 << 40).contains(&n)) => Ok(s.parse().unwrap()),
            _ => Err(format!("{name} must be a whole number above zero")),
        };
        Ok(Limits {
            memory: number("TROTH_MEMORY_MB", 4 << 10)? << 20,
            time: Duration::from_secs(number("TROTH_SECONDS", 600)?),
        })
    }
}

fn output(command: &str, args: &[&str]) -> String {
    let mut command = Command::new(command);
    command.args(args).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null());
    let child = {
        // See `Watched::spawn`.
        let _one = PIPE.lock().unwrap_or_else(PoisonError::into_inner);
        command.spawn()
    };
    child
        .and_then(Child::wait_with_output)
        .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
        .unwrap_or_default()
}

/// Looks at the memory of one process again and again.
struct Meter {
    pid: String,
    /// What `footprint` said the last time, and the digits of the time that the process had run for, such as 123 for 0:01.23.
    footprint: u64,
    ran: u64,
}

impl Meter {
    fn new(pid: u32) -> Meter {
        Meter { pid: pid.to_string(), footprint: 0, ran: 0 }
    }

    /// The memory that the process uses now, or 0 if nothing tells.
    fn memory(&mut self) -> u64 {
        let line = output("ps", &["-o", "rss=,time=", "-p", &self.pid]);
        let (resident, ran) = line.trim().split_once(' ').unwrap_or_default();
        let ran = ran.chars().filter(char::is_ascii_digit).collect::<String>().parse().unwrap_or(0);
        // Resident memory leaves out what macOS has compressed, so on a full computer it stops growing. `footprint` doesn't, but
        // takes ten times as long as `ps`. A process that has run for 0.02 s since then can't have much more memory, and starting
        // `ps` takes that long after a while. A server may wait for days.
        if cfg!(target_os = "macos") && ran > self.ran + 2 {
            let text = output("footprint", &["-f", "bytes", "--noCategories", "-p", &self.pid]);
            let bytes = |l: &str| l.trim().strip_prefix("phys_footprint: ")?.split(' ').next()?.parse().ok();
            self.footprint = text.lines().find_map(bytes).unwrap_or(0);
            self.ran = ran;
        }
        self.footprint.max(resident.parse::<u64>().unwrap_or(0) * 1024)
    }
}

/// Ends this program with exit code 2 when it uses too much memory itself, and tells `say` why.
pub fn watch_self(limits: Limits, say: fn(&str)) {
    std::thread::spawn(move || {
        let mut meter = Meter::new(std::process::id());
        loop {
            std::thread::sleep(INTERVAL);
            if meter.memory() > limits.memory {
                say(&format!("troth: stopped, because it used more than {} MB", limits.memory >> 20));
                std::process::exit(2);
            }
        }
    });
}

/// Reads `+ PID` and `- PID`. When the pipe closes, because `troth` ended or was killed, stops the processes that
/// are left and removes their files. Signals from the keyboard go to it too, so it ignores them.
const WATCHER: &str = r#"
trap '' INT TERM HUP
pids=' '
while read -r op pid; do
  case $op in
    +) pids="$pids$pid " ;;
    -) pids="${pids%% $pid *} ${pids#* $pid }" ;;
  esac
done
[ "$pids" = ' ' ] || kill -9 $pids
rm -rf "$1"-*
"#;

/// One watcher for all runs of `trothck`.
static PIPE: Mutex<Option<ChildStdin>> = Mutex::new(None);

/// Where [`crate::checker`] keeps the files that it exchanges with `trothck`: this, a hyphen and a number.
pub fn scratch_prefix() -> std::path::PathBuf {
    std::env::temp_dir().join(format!("troth-{}", std::process::id()))
}

/// A process that is stopped if this one ends before the value is dropped. Drop it only after waiting for the process,
/// so that its number can't belong to another one yet.
pub struct Watched(u32);

impl Watched {
    /// Starts the command. One process at a time: macOS can't create a pipe that new processes don't inherit in one step,
    /// so a watcher that another thread starts in between would keep the pipe open, and reading from it would never end.
    pub fn spawn(command: &mut Command) -> io::Result<(Child, Watched)> {
        let mut pipe = PIPE.lock().unwrap_or_else(PoisonError::into_inner);
        let mut child = command.spawn()?;
        match Self::register(&mut pipe, child.id()) {
            Ok(watched) => Ok((child, watched)),
            Err(e) => {
                let _ = child.kill().and_then(|()| child.wait());
                Err(e)
            }
        }
    }

    fn register(pipe: &mut Option<ChildStdin>, pid: u32) -> io::Result<Watched> {
        if pipe.is_none() {
            let mut sh = Command::new("sh");
            sh.args(["-c", WATCHER, "sh"]).arg(scratch_prefix());
            sh.stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::null());
            *pipe = sh.spawn()?.stdin;
        }
        writeln!(pipe.as_mut().expect("it is piped"), "+ {pid}")?;
        Ok(Watched(pid))
    }
}

impl Drop for Watched {
    fn drop(&mut self) {
        if let Some(pipe) = PIPE.lock().unwrap_or_else(PoisonError::into_inner).as_mut() {
            let _ = writeln!(pipe, "- {}", self.0);
        }
    }
}

fn read_all(mut pipe: impl Read) -> io::Result<Vec<u8>> {
    let mut out = vec![];
    pipe.read_to_end(&mut out).map(|_| out)
}

/// Runs a command to its end, or stops it when it exceeds `limits`. `name` is for messages.
pub fn run(command: &mut Command, name: &str, input: &str, limits: Limits) -> Result<Output, String> {
    let input = input.to_string();
    let send = move |mut stdin: ChildStdin| _ = stdin.write_all(input.as_bytes());
    connect(command, name, send, read_all, limits)
}

/// The same, where `send` writes the input and `receive` reads the output, each in a thread of its own. Nobody waits for
/// `send`, because it may wait for more input after the command has ended.
pub fn connect(
    command: &mut Command,
    name: &str,
    send: impl FnOnce(ChildStdin) + Send + 'static,
    receive: impl FnOnce(ChildStdout) -> io::Result<Vec<u8>> + Send + 'static,
    limits: Limits,
) -> Result<Output, String> {
    let program = Path::new(command.get_program()).display().to_string();
    let fail = |e: io::Error| format!("can't run {program}: {e}");
    command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let (mut child, _watched) = Watched::spawn(command).map_err(fail)?;
    let (start, mut meter) = (Instant::now(), Meter::new(child.id()));
    let stdin = child.stdin.take().unwrap();
    std::thread::spawn(move || send(stdin));
    let (stdout, stderr) = (child.stdout.take().unwrap(), child.stderr.take().unwrap());
    let (tell, done) = mpsc::channel();
    let tell_too = tell.clone();
    // One thread for each pipe, so that neither side blocks on a full one.
    std::thread::spawn(move || tell.send((0, receive(stdout))));
    std::thread::spawn(move || tell_too.send((1, read_all(stderr))));
    let mut got = [None, None];
    let mut pause = Duration::from_millis(1);
    let why = loop {
        if let [Some(stdout), Some(stderr)] = &mut got {
            if let Some(status) = child.try_wait().map_err(fail)? {
                return Ok(Output { status, stdout: take(stdout), stderr: take(stderr) });
            }
            // It can go on after it has closed both, and nothing tells when it ends.
            std::thread::sleep(pause);
            pause = INTERVAL.min(pause * 2);
        } else {
            match done.recv_timeout(INTERVAL) {
                Ok((i, Ok(text))) => {
                    got[i] = Some(text);
                    continue;
                }
                // It may wait for input that never comes.
                Ok((_, Err(e))) => break format!("{name}: {e}"),
                Err(_) => {}
            }
        }
        let Limits { memory: most, time } = limits;
        if meter.memory() > most {
            break format!("{name} was stopped, because it used more than {} MB", most >> 20);
        } else if start.elapsed() > time {
            break format!("{name} was stopped, because it ran for more than {} s", time.as_secs());
        }
    };
    child.kill().and_then(|()| child.wait()).map_err(fail)?;
    // What it had written still goes out. A process that it started can keep a pipe open, and nobody waits for that.
    while done.recv_timeout(Duration::from_secs(1)).is_ok() {}
    Err(why)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `ps` too, or a process that another thread starts keeps its pipe open. Then the limits would wait for that one to end.
    #[test]
    fn one_process_is_started_at_a_time() {
        let pipe = PIPE.lock().unwrap();
        let (send, done) = std::sync::mpsc::channel();
        std::thread::spawn(move || send.send(Meter::new(std::process::id()).memory()));
        assert!(done.recv_timeout(Duration::from_secs(1)).is_err());
        drop(pipe);
        assert!(done.recv().unwrap() > 0);
    }
}
