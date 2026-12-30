"""Reproduce individual checks in isolated working directories."""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE.")

ROOT = Path(__file__).resolve().parent
EXPECTED = ROOT / "expected"


def run(d, *args):
    result = subprocess.run(args, cwd=d, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        result.check_returncode()
    return result.stdout.strip()


def compare(data, name):
    if data.strip() != (EXPECTED / name).read_text().strip():
        raise ValueError(f"Result differs from expected/{name}")


def recorded():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        if sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"File changed: {name}")
    with (EXPECTED / "search.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    reference = {}
    for row in rows:
        t, n, m, threshold, visits, v, front = map(int, list(row.values())[:7])
        reference[t, n, m] = (threshold, visits, v, front, row["found"])
        assert visits > 0 and v < (64 if t == 1361 else 128)
        if t == 1361:
            assert threshold == 0 and row["found"] == str((n, m) == (6, 2))
        else:
            assert threshold == 641 and front == 0 and row["found"] == "-"
    assert len(rows) == 29
    assert set(reference) == {(t, n, m) for t, n in
                             [(1361, 4), (1361, 5), (1361, 6), (2593, 7), (5009, 7)]
                             for m in range(1, n + 1)}
    assert sum(v[3] for (t, n, m), v in reference.items() if n == 5) == 13
    assert reference[1361, 6, 2][3] == 3434
    print("PASS file checksums and coverage of recorded splits", flush=True)
    return reference


def task(parent, section, name=None):
    return shutil.copytree(ROOT / section, parent / (name or section))


def quick(parent):
    checks = task(parent, "checks")
    for name in ["peak", "cost65", "cost_cross", "cost_bound"]:
        compare(run(checks, sys.executable, "-B", name + ".py"), name + ".log")
    cert = task(parent, "certificates", "classes")
    compare(run(cert, sys.executable, "-B", "classes.py"), "classes.log")
    search = task(parent, "search", "tails")
    compare(run(search, sys.executable, "-B", "alltails.py"), "tails.log")
    print("PASS peak, slice costs, prime relations and both integer tails", flush=True)


def lean(parent):
    d = task(parent, "lean")
    print(run(d, "bash", "lean.sh"), flush=True)
    for name in ["short.log", "second.log"]:
        compare((d / name).read_text(), name)


def certificates(parent):
    d = task(parent, "certificates")
    print(run(d, "bash", "verify.sh"), flush=True)
    for name in ["checks.log", "classes.log"]:
        compare((d / name).read_text(), name)
    print("PASS four certificates and modified-weight rejection", flush=True)


def check_split(prefix, key, reference):
    t, n, m = key
    stat = prefix.with_suffix(".stat").read_text().strip()
    front = len(prefix.with_suffix(".front").read_bytes().splitlines())
    assert prefix.with_suffix(".ok").exists()
    assert stat.startswith(f"DONE T={t} n={n} mul={m} front={front} ")
    visits = sum(map(int, stat.split(" nodes ")[1].split(" max_v2 ")[0].split()))
    v = max(map(int, stat.split(" max_v2 ")[1].split(" threshold=")[0].split()))
    if t == 1361:
        line = prefix.with_suffix(".res").read_text().splitlines()[-1]
        match = re.fullmatch(rf"COMPLETE front {front} visits [0-9]+ found (True|False)", line)
        assert match
        result = (0, visits, v, front, match[1])
    else:
        assert " threshold=641 " in stat and not front
        result = (641, visits, v, front, "-")
    assert result == reference[key], (key, result, reference[key])
    print("PASS split", t, n, m, flush=True)


def depth(parent, reference):
    d = task(parent, "search", "depth")
    run(d, "bash", "run.sh", "1361")
    for n in (4, 5, 6):
        for m in range(1, n + 1):
            check_split(d / f"1361-{n}-{m}", (1361, n, m), reference)
    assert (d / "1361-6-2.front").read_bytes() == (d / "candidates.txt").read_bytes()
    compare(run(d, sys.executable, "-B", "alltails.py"), "tails.log")
    print("PASS six stages and two factorizations", flush=True)


def seven(parent, reference):
    for t in [2593, 5009]:
        for part, splits in [("A", [1, 2, 5]), ("B", [3, 4, 6, 7])]:
            name = f"seven{t}{part}"
            d = task(parent, "search", name)
            run(d, "bash", name + ".sh")
            for m in splits:
                check_split(d / str(m), (t, 7, m), reference)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", default="quick",
                        choices=["records", "quick", "lean", "certificates", "depth", "seven", "all"])
    mode = parser.parse_args().mode
    reference = recorded()
    with TemporaryDirectory() as tmp:
        parent = Path(tmp)
        if mode in ("quick", "all"):
            quick(parent)
        if mode in ("lean", "all"):
            lean(parent)
        if mode in ("certificates", "seven", "all"):
            certificates(parent)
        if mode in ("depth", "all"):
            depth(parent, reference)
        if mode in ("seven", "all"):
            seven(parent, reference)


if __name__ == "__main__":
    main()
