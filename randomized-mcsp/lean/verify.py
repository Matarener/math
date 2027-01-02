"""Rebuild, run the finite checks, audit theorem dependencies and compare the catalogue."""
import os
from pathlib import Path
import subprocess
import sys

import catalog

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
if not __debug__ or os.getenv("PYTHONOPTIMIZE"):
    raise SystemExit("Enable assertions and unset PYTHONOPTIMIZE")
env = os.environ.copy()
env.pop("LEAN_PATH", None)
env["PYTHONIOENCODING"] = "utf-8"
env["PYTHONHASHSEED"] = "0"
env["PYTHONDONTWRITEBYTECODE"] = "1"
checks = ("gap", "xor", "code", "rr", "ws", "sampling", "oracle", "rank", "compensation", "anchor")
log_path = ROOT / "verification.local.txt"

with log_path.open("w", encoding="utf-8", newline="\n") as log:
    def record(message):
        print(message, file=log, flush=True)
        print(message, flush=True)

    def run(*args):
        shown = ("python", *args[1:]) if args[0] == sys.executable else args
        record("$ " + " ".join(shown))
        proc = subprocess.run(args, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8")
        print(proc.stdout, end="", file=log, flush=True)
        if proc.returncode or "warning:" in proc.stdout or "error:" in proc.stdout:
            raise SystemExit("Check failed. See verification.local.txt")
        return proc.stdout

    if "version 4.24.0" not in run("lake", "env", "lean", "--version"):
        raise SystemExit("Expected Lean 4.24.0")
    run("lake", "build")
    for suffix in checks:
        run(sys.executable, "check_" + suffix + ".py")
    count = catalog.check_axioms(run("lake", "env", "lean", "Axioms.lean"))
    record(f"PASS: {count} named theorems. Allowed axioms: propext, Classical.choice, Quot.sound.")
    run(sys.executable, "catalog.py")
    record("PASS: all 10 finite checks and the checked-in topic pages, index and LaTeX tables.")
