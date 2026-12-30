import subprocess, sys, re, os
for i in sys.argv[2:]:
    try:
        o = subprocess.run(["target/plant/release/ghost", sys.argv[1]], capture_output=True, text=True, timeout=25, env={**os.environ, "PLANT": i})
        n = re.findall(r'"(WRONG|REFUSED)": (\d+)', o.stdout); print("plant", i, n or "NOT NOTICED", o.stderr[-150:] if o.returncode else "", flush=True)
    except subprocess.TimeoutExpired: print("plant", i, "runs forever", flush=True)
