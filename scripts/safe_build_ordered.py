#!/usr/bin/env python3
"""Safe single-module topological Lean builder for low-memory environments (e.g. 15 GB WSL2):
- Pins process group to at most 2 CPU cores (`taskset -c 0,1`)
- Builds strictly ONE module at a time in the order specified
- Enforces an 8000 MB process-group RSS cap via /proc/*/status

Usage:
  python3 scripts/safe_build_ordered.py AsymptoticMagic.Basic AsymptoticMagic.GaussianInt ...
  python3 scripts/safe_build_ordered.py --all
"""
import os
import signal
import subprocess
import sys
import tempfile
import time

RSS_CAP_MB = 8000

DEFAULT_ORDER = [
    "AsymptoticMagic.Basic",
    "AsymptoticMagic.GaussianInt",
    "AsymptoticMagic.PauliGroup",
    "AsymptoticMagic.GeneralLowerBound",
    "AsymptoticMagic.ContextualityDefs",
    "AsymptoticMagic.AsymptoticContextuality",
    "AsymptoticMagic.AsymptoticBarriers",
    "AsymptoticMagic.AsymptoticChar2Theory",
    "AsymptoticMagic.AsymptoticPauliSlicing",
    "AsymptoticMagic.AsymptoticSubspaceAndRealSIC",
    "AsymptoticMagic",
]


def pgid_rss_mb(pgid: int) -> float:
    total_kb = 0
    for name in os.listdir("/proc"):
        if not name.isdigit():
            continue
        try:
            pid = int(name)
            if os.getpgid(pid) != pgid:
                continue
            with open(f"/proc/{pid}/status", "r", encoding="utf-8") as f:
                for line in f:
                    if line.startswith("VmRSS:"):
                        total_kb += int(line.split()[1])
                        break
        except (OSError, ProcessLookupError, ValueError):
            continue
    return total_kb / 1024.0


def build_one(target: str, log_dir: str) -> int:
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, f"safe_build_{target.replace('.', '_')}.log")
    env = os.environ.copy()
    elan_bin = os.path.expanduser("~/.elan/bin")
    local_bin = os.path.expanduser("~/.local/bin")
    env["PATH"] = f"{elan_bin}:{local_bin}:{env.get('PATH', '')}"
    t0 = time.time()
    peak = 0.0
    with open(log_path, "wb") as logf:
        proc = subprocess.Popen(
            ["taskset", "-c", "0,1", "lake", "--no-ansi", "build", target],
            stdout=logf,
            stderr=subprocess.STDOUT,
            env=env,
            start_new_session=True,
        )
        pgid = proc.pid
        while proc.poll() is None:
            rss = pgid_rss_mb(pgid)
            if rss > peak:
                peak = rss
            if rss > RSS_CAP_MB:
                os.killpg(pgid, signal.SIGKILL)
                proc.wait()
                print(
                    f"ABORTED {target}: PGID RSS {rss:.1f} MB > {RSS_CAP_MB} MB",
                    file=sys.stderr,
                    flush=True,
                )
                return 137
            time.sleep(0.5)
        rc = proc.returncode
    dt = time.time() - t0
    print(
        f"[{'OK' if rc == 0 else 'FAIL'}] {target:48s} rc={rc} elapsed={dt:5.1f}s peak_rss={peak:6.1f} MB",
        flush=True,
    )
    if rc != 0:
        with open(log_path, "r", encoding="utf-8", errors="replace") as f:
            print(f.read()[-4000:], file=sys.stderr, flush=True)
    return rc


def main() -> int:
    args = sys.argv[1:]
    if not args or args == ["--all"]:
        targets = DEFAULT_ORDER
    else:
        targets = args
    log_dir = os.path.join(tempfile.gettempdir(), "asymptotic_magic_build_logs")
    for target in targets:
        rc = build_one(target, log_dir)
        if rc != 0:
            return rc
    return 0


if __name__ == "__main__":
    sys.exit(main())
