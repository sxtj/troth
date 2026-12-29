#!/usr/bin/env python3
"""Runs a command under a memory and time limit, one such command at a time on the whole computer.

    limit.py [--seconds N] [--log FILE] [--label TEXT] GIGABYTES COMMAND..
    limit.py --status     what is running
    limit.py --stop       emergency stop: kills the running command and everything it started

Everything the command started is killed when it ends, when the limits are exceeded, when the computer runs short of
memory, and when limit.py itself is stopped or killed. A run inside another run doesn't wait for the lock.

Memory is the sum over all processes of the larger of resident memory and, on macOS, the physical footprint. Resident
memory alone leaves out what macOS has compressed, so a process that is too large for the computer may look small.
macOS ignores `ulimit -v`, so the only way is to look, five times a second. A process can grow in between.

--log appends one line of JSON: command, reason for the end, exit code, seconds, peak memory in MB, limits.
Exit code: that of the command, 128 + N if signal N ended it, or 124 if limit.py stopped it.
"""
import argparse, ctypes, fcntl, json, os, resource, signal, subprocess, sys, time

MACOS = sys.platform == "darwin"
LOCK = os.environ.get("TROTH_LIMIT_LOCK") or os.path.join("/tmp", f"troth-limit-{os.getuid()}.lock")
INTERVAL = 0.2
RESERVE = 2.0  # GB that must stay free when a command starts
SWAP = 1.0  # GB of swap growth that stops a command
libproc = ctypes.CDLL("/usr/lib/libproc.dylib") if MACOS else None


def footprint(pid):
    """Physical footprint in bytes, or 0 if unknown."""
    if not MACOS:
        try:
            with open(f"/proc/{pid}/status") as f:
                return 1024 * sum(int(l.split()[1]) for l in f if l.startswith(("VmRSS:", "VmSwap:")))
        except OSError:
            return 0
    info = (ctypes.c_uint64 * 64)()  # rusage_info_v0: a UUID, then ri_user_time ... ri_phys_footprint
    return info[9] if libproc.proc_pid_rusage(pid, 0, info) == 0 else 0


def sysctl(name):
    return subprocess.run(["sysctl", "-n", name], capture_output=True, text=True).stdout


def free():
    """GB that can still be used without swapping."""
    if MACOS:
        return int(sysctl("hw.memsize")) * int(sysctl("kern.memorystatus_level")) / 100 / 2**30
    with open("/proc/meminfo") as f:
        return next(int(l.split()[1]) for l in f if l.startswith("MemAvailable:")) / 2**20


def swap():
    """GB of swap in use."""
    if MACOS:
        return float(sysctl("vm.swapusage").split("used = ")[1].split("M")[0]) / 1024
    with open("/proc/meminfo") as f:
        m = {l.split(":")[0]: int(l.split()[1]) for l in f}
    return (m["SwapTotal"] - m["SwapFree"]) / 2**20


def short_of_memory():
    """macOS reports 1 for normal, 2 for warning and 4 for critical."""
    return int(sysctl("kern.memorystatus_vm_pressure_level")) > 1 if MACOS else free() < 0.5


class Group:
    """A process, its process group and all descendants that were seen, also those that left the group."""

    def __init__(self, pid):
        self.root, self.known = pid, {pid: None}

    def look(self):
        """Memory in GB now."""
        out = subprocess.run(["ps", "-axo", "pid=,ppid=,pgid=,rss=,lstart="], capture_output=True, text=True).stdout
        rows = [l.split(None, 4) for l in out.splitlines()]
        rows = {int(r[0]): (int(r[1]), int(r[2]), int(r[3]), r[4]) for r in rows if len(r) == 5}
        # A known number with another start time is another process.
        live = {p: s for p, s in self.known.items() if p in rows and s in (None, rows[p][3])}
        size = -1
        while len(live) != size:
            size = len(live)
            live |= {p: r[3] for p, r in rows.items() if r[0] in live or r[1] == self.root}
        self.known = {p: rows[p][3] for p in live}
        return sum(max(rows[p][2] * 1024, footprint(p)) for p in live) / 2**30

    def kill(self):
        # Twice, for a process that was started between looking and killing.
        for _ in range(2):
            try:
                os.killpg(self.root, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
            self.look()
            for p in self.known:
                try:
                    os.kill(p, signal.SIGKILL)
                except ProcessLookupError:
                    pass


def guard(pipe):
    """Runs in a process of its own. If limit.py dies without saying goodbye, kills what it had started."""
    os.setsid()
    for s in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
        signal.signal(s, signal.SIG_IGN)
    group = None
    with os.fdopen(pipe) as lines:
        for line in lines:
            if line == "bye\n":
                os._exit(0)
            root, *known = json.loads(line)
            group = group or Group(root)
            group.known = {int(p): s for p, s in known[0].items()}
    if group:
        group.kill()
    os._exit(0)


def running():
    try:
        with open(LOCK) as f:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return None
    except FileNotFoundError:
        return None
    except BlockingIOError:
        with open(LOCK) as f:
            return json.loads(f.read() or "{}")


def main():
    if sys.argv[1:] in (["--status"], ["--stop"]):
        job = running()
        print(f"limit.py: {job}" if job is not None else "limit.py: nothing is running")
        if job and sys.argv[1] == "--stop":
            os.kill(job["pid"], signal.SIGTERM)
        return 0
    args = argparse.ArgumentParser(usage=__doc__)
    args.add_argument("--seconds", type=float, default=float("inf"))
    args.add_argument("--log")
    args.add_argument("--label")
    args.add_argument("gigabytes", type=float)
    args.add_argument("command", nargs=argparse.REMAINDER)
    args = args.parse_args()
    if not args.command:
        sys.exit("limit.py: no command")

    starting, early = False, None

    def stopped(number, _):
        nonlocal early
        if starting:
            early = number
        else:
            raise SystemExit(f"signal {number}")

    for s in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
        signal.signal(s, stopped)

    nested = "TROTH_LIMIT" in os.environ
    if not nested:
        lock = open(os.open(LOCK, os.O_RDWR | os.O_CREAT, 0o600), "r+")
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print(f"limit.py: waiting for {lock.read()}", file=sys.stderr, flush=True)
            fcntl.flock(lock, fcntl.LOCK_EX)
        lock.seek(0)
        lock.truncate()
        json.dump({"pid": os.getpid(), "since": time.strftime("%H:%M:%S"), "command": args.command}, lock)
        lock.flush()
        if free() < args.gigabytes + RESERVE:
            sys.exit(f"limit.py: only {free():.1f} GB are free, {args.gigabytes} GB and {RESERVE} in reserve are needed")

    # The guard keeps the lock until it is done, because it inherits the open file.
    ours, theirs = os.pipe()
    if (watcher := os.fork()) == 0:
        os.close(theirs)
        guard(ours)
    os.close(ours)
    tell = os.fdopen(theirs, "w", buffering=1)

    start, first_swap = time.time(), swap()
    peak, reason, code = 0.0, "exit", None
    # A signal has to wait until the command can be stopped, or it would go on without a limit.
    starting = True
    child = subprocess.Popen(args.command, start_new_session=True, env=os.environ | {"TROTH_LIMIT": "1"})
    group = Group(child.pid)
    try:
        starting = False
        if early:
            raise SystemExit(f"signal {early}")
        while True:
            tell.write(json.dumps([child.pid, group.known]) + "\n")
            try:
                code = child.wait(INTERVAL)
                break
            except subprocess.TimeoutExpired:
                pass
            now = group.look()
            peak = max(peak, now)
            if now > args.gigabytes:
                reason = "memory"
            elif time.time() - start > args.seconds:
                reason = "time"
            elif short_of_memory():
                reason = "pressure"
            elif swap() - first_swap > SWAP:
                reason = "swap"
            else:
                continue
            break
    except SystemExit as e:
        reason = str(e)
    finally:
        for s in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
            signal.signal(s, signal.SIG_IGN)
        group.kill()
        child.wait()
        tell.write("bye\n")
        os.waitpid(watcher, 0)
    seconds = time.time() - start
    # For commands that end before the first look: the largest single process.
    peak = max(peak, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / (2**30 if MACOS else 2**20))
    code = 124 if reason != "exit" else code if code >= 0 else 128 - code
    if reason != "exit":
        what = " ".join(args.command)[:200]
        print(f"limit.py: stopped ({reason}) after {seconds:.1f} s at {peak:.1f} GB: {what}", file=sys.stderr)
    if args.log:
        record = {"label": args.label, "command": args.command, "reason": reason, "code": code}
        record |= {"seconds": round(seconds, 2), "peak_mb": round(peak * 1024), "limit_gb": args.gigabytes}
        with open(args.log, "a") as f:
            f.write(json.dumps(record) + "\n")
    return code


if __name__ == "__main__":
    sys.exit(main())
