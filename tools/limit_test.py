#!/usr/bin/env python3
"""Tests limit.py by breaking things on purpose, with small limits. Run it after a change: python3 tools/limit_test.py"""
import json, os, signal, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
dir = tempfile.TemporaryDirectory()
LOCK, LOG = os.path.join(dir.name, "lock"), os.path.join(dir.name, "log")
ENV = {k: v for k, v in os.environ.items() if k != "TROTH_LIMIT"} | {"TROTH_LIMIT_LOCK": LOCK}


def start(*args, program=(f"{HERE}/limit.py",)):
    return subprocess.Popen([sys.executable, *program, "--log", LOG, *args], env=ENV, stderr=subprocess.PIPE)


def last():
    with open(LOG) as f:
        return json.loads(f.readlines()[-1])


def sleepers(seconds):
    """Processes `sleep SECONDS`. Each test uses another number, so they can be told apart."""
    out = subprocess.run(["pgrep", "-f", f"^sleep {seconds}$"], capture_output=True, text=True).stdout
    return [int(p) for p in out.split()]


def wait_until(what, seconds=10):
    end = time.time() + seconds
    while not what():
        assert time.time() < end, "waited too long"
        time.sleep(0.05)


# A child that leaves the process group, and whose parent is gone.
STRAY = "import os,time\nif os.fork()==0:\n os.setsid()\n if os.fork()==0: os.execvp('sleep',['sleep','{0}'])\n time.sleep(1)\n os._exit(0)\ntime.sleep({1})"


def exit_codes():
    for code in 0, 7:
        assert start("1", "sh", "-c", f"exit {code}").wait() == code
        assert last()["reason"] == "exit" and last()["code"] == code
    assert start("1", "sh", "-c", "kill -9 $$").wait() == 128 + 9


def memory():
    p = start("0.3", sys.executable, "-c", "import time\nx=[]\nwhile 1: x.append(bytearray(b'x'*(20<<20))); time.sleep(.05)")
    assert p.wait(30) == 124
    assert last()["reason"] == "memory" and 300 < last()["peak_mb"] < 900, last()


def memory_of_several_processes():
    one = "import time; x=bytearray(b'x'*(150<<20)); time.sleep(30)"
    p = start("0.4", "sh", "-c", f'for i in 1 2 3 4; do "{sys.executable}" -c "{one}" & done; wait')
    assert p.wait(30) == 124 and last()["reason"] == "memory", last()


def seconds():
    assert start("--seconds", "1", "1", "sh", "-c", "sleep 1001 & sleep 1001").wait(10) == 124
    assert last()["reason"] == "time" and not sleepers(1001)


def left_over():
    assert start("1", "sh", "-c", "sleep 1002 & exit 0").wait(10) == 0
    assert not sleepers(1002)


def stray():
    assert start("--seconds", "2", "1", sys.executable, "-c", STRAY.format(1003, 60)).wait(10) == 124
    assert not sleepers(1003)


def signals():
    for number, name in (signal.SIGTERM, 1004), (signal.SIGINT, 1005), (signal.SIGHUP, 1006):
        p = start("1", "sleep", str(name))
        wait_until(lambda: sleepers(name))
        p.send_signal(number)
        assert p.wait(10) == 124 and not sleepers(name)
        assert last()["reason"] == f"signal {number.value}", last()


# limit.py with a pause after it has started the command, before it can clean up.
SLOW = f"""import sys, time
sys.path.insert(0, {HERE!r})
import limit
class Group(limit.Group):
    def __init__(self, pid):
        time.sleep(1)
        super().__init__(pid)
limit.Group = Group
sys.exit(limit.main())"""


def early_signal():
    p = start("1", "sleep", "1010", program=("-c", SLOW))
    wait_until(lambda: sleepers(1010))
    p.terminate()
    assert p.wait(10) == 124 and not sleepers(1010)
    assert last()["reason"] == "signal 15", last()


def killed():
    p = start("1", sys.executable, "-c", STRAY.format(1007, 60))
    wait_until(lambda: sleepers(1007))
    time.sleep(1)
    p.kill()
    wait_until(lambda: not sleepers(1007))


def one_at_a_time():
    a = start("1", "sleep", "1008")
    wait_until(lambda: sleepers(1008))
    b = start("1", "sleep", "1009")
    time.sleep(1)
    assert not sleepers(1009)
    subprocess.run([sys.executable, f"{HERE}/limit.py", "--stop"], env=ENV, check=True, capture_output=True)
    assert a.wait(10) == 124 and not sleepers(1008)
    wait_until(lambda: sleepers(1009))
    b.terminate()
    b.wait(10)
    assert not sleepers(1009)


def nested():
    assert start("1", sys.executable, f"{HERE}/limit.py", "1", "sh", "-c", "exit 3").wait(10) == 3


def too_large_for_the_computer():
    assert start("100000", "sh", "-c", "exit 0").wait(10) == 1


for test in (exit_codes, memory, memory_of_several_processes, seconds, left_over, stray, signals, early_signal, killed, one_at_a_time,
             nested, too_large_for_the_computer):
    test()
    print(f"{test.__name__}: ok", flush=True)
