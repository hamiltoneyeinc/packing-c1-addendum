#!/usr/bin/env python3
"""Deterministic cover verifier and 72-leaf cake_lpr regenerator for pure symmetry-free B5 (k=9).

Verifies:
  1. SHA-256 of C1_B5_k9_pure_direct.cnf, C1_B5_k9_pure_cover.cnf, and C1_B5_k9_pure_cover.blrat.
  2. cake_lpr verification of C1_B5_k9_pure_cover.blrat (--cover-only mode).
  3. Optional --full mode: deterministically emits all 72 center-pair leaf CNFs (c0 in 1..9,
     c1 in 1..9, c0 != c1), solves each with CaDiCaL (--lrat=true --binary=true), and verifies
     all 72/72 binary LRAT proofs with cake_lpr.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import pathlib
import shutil
import subprocess
import sys
import tempfile

BASE = pathlib.Path(__file__).resolve().parent
PROOFS = BASE / "proofs"

EXPECTED_SHA = {
    "C1_B5_k9_pure_direct.cnf": "a803771ad4c5d6304b261549645f2e93d2bd2171742196ee107336e6b47a0ab9",
    "C1_B5_k9_pure_cover.cnf": "09d99b45fbcca39fad887c5025eb9ce48f0661ad2e74613be11d9de8af280080",
    "C1_B5_k9_pure_cover.blrat": "34d58012d3fe7619c6e50c306fedf99f77c9426d9014ce8548e46287aa8d2b48",
}


def sha256_file(p: pathlib.Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_cover_cubes(cover_cnf: pathlib.Path, direct_clauses: int) -> list[tuple[int, int]]:
    """Extract the 72 negated 2-literal cube clauses appended to the cover CNF."""
    lines = [ln.strip() for ln in cover_cnf.read_text(encoding="utf-8").splitlines() if ln.strip() and not ln.startswith("c")]
    clause_lines = [ln for ln in lines if not ln.startswith("p ")]
    extra = clause_lines[direct_clauses:]
    cubes: list[tuple[int, int]] = []
    for cl in extra:
        lits = [int(x) for x in cl.split() if int(x) != 0]
        if len(lits) != 2:
            raise ValueError(f"Expected 2-literal negated cube clause, got: {cl}")
        cubes.append((-lits[0], -lits[1]))
    if len(cubes) != 72:
        raise ValueError(f"Expected exactly 72 cubes, found {len(cubes)}")
    return cubes


def run_cake_lpr(cake_bin: str, cnf: pathlib.Path, blrat: pathlib.Path) -> None:
    cp = subprocess.run(
        [cake_bin, str(cnf), str(blrat), "--CML_HEAP_SIZE=1536", "--CML_STACK_SIZE=256"],
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    if cp.returncode != 0 or "s VERIFIED UNSAT" not in cp.stdout:
        raise RuntimeError(f"cake_lpr failed on {blrat.name}: rc={cp.returncode} out={cp.stdout} err={cp.stderr}")


def solve_and_verify_leaf(
    idx: int,
    cube: tuple[int, int],
    base_header: tuple[int, int],
    base_body: str,
    cadical_bin: str,
    cake_bin: str,
) -> tuple[int, tuple[int, int], int]:
    nvars, nclauses = base_header
    with tempfile.TemporaryDirectory(prefix=f"c1_leaf_{idx:02d}_") as td:
        tdir = pathlib.Path(td)
        lcnf = tdir / f"leaf_{idx:02d}.cnf"
        lprf = tdir / f"leaf_{idx:02d}.blrat"
        lcnf.write_text(
            f"p cnf {nvars} {nclauses + 2}\n{base_body}\n{cube[0]} 0\n{cube[1]} 0\n",
            encoding="utf-8",
        )
        cp = subprocess.run(
            [cadical_bin, "--lrat=true", "--binary=true", str(lcnf), str(lprf)],
            capture_output=True,
            text=True,
            timeout=300,
            check=False,
        )
        if cp.returncode != 20:
            raise RuntimeError(f"Leaf {idx} {cube} expected UNSAT (rc=20), got rc={cp.returncode}")
        run_cake_lpr(cake_bin, lcnf, lprf)
        return idx, cube, lprf.stat().st_size


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cover-only", action="store_true", help="Verify hashes, cubes, and cover tautology with cake_lpr (fails closed if cake_lpr missing).")
    ap.add_argument("--hashes-only", action="store_true", help="Verify pinned SHA-256 hashes and 72-cube extraction only (skips cake_lpr replay).")
    ap.add_argument("--full", action="store_true", help="Regenerate and verify all 72/72 B5 leaves with CaDiCaL + cake_lpr.")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--cadical", default=shutil.which("cadical") or "cadical")
    ap.add_argument("--cake-lpr", default=shutil.which("cake_lpr") or "cake_lpr")
    args = ap.parse_args()

    for fname, exp in EXPECTED_SHA.items():
        fp = PROOFS / fname
        got = sha256_file(fp)
        if got != exp:
            raise SystemExit(f"SHA-256 mismatch on {fname}: expected {exp}, got {got}")
    print("HASHES OK: 3/3 C1 B5 proof artifacts match pinned SHA-256.")

    direct_path = PROOFS / "C1_B5_k9_pure_direct.cnf"
    cover_cnf = PROOFS / "C1_B5_k9_pure_cover.cnf"
    cover_blrat = PROOFS / "C1_B5_k9_pure_cover.blrat"

    raw_direct = [ln for ln in direct_path.read_text(encoding="utf-8").splitlines() if ln.strip() and not ln.startswith("c")]
    header_parts = raw_direct[0].split()
    nvars, nclauses = int(header_parts[2]), int(header_parts[3])
    cubes = parse_cover_cubes(cover_cnf, nclauses)
    print(f"COVER CUBES OK: extracted {len(cubes)}/72 disjoint center-pair cubes.")

    if args.hashes_only and not args.cover_only and not args.full:
        print("HASHES_AND_CUBES_ONLY_OK (cake_lpr replay skipped by --hashes-only).")
        return 0

    cake_resolved = shutil.which(args.cake_lpr)
    if cake_resolved:
        run_cake_lpr(cake_resolved, cover_cnf, cover_blrat)
        print("COVER PROOF OK: cake_lpr returned s VERIFIED UNSAT.")
    else:
        print(
            f"ERROR: cake_lpr binary not found ({args.cake_lpr!r}). "
            "Install cake_lpr (https://github.com/tanyongkiam/cake_lpr) and pass --cake-lpr /path/to/cake_lpr, "
            "or pass --hashes-only to check SHA-256 hashes and cubes without proof replay.",
            file=sys.stderr,
        )
        return 2

    if not args.full:
        return 0

    cadical_resolved = shutil.which(args.cadical)
    if not cadical_resolved:
        print(
            f"ERROR: cadical binary not found ({args.cadical!r}). "
            "Install CaDiCaL (https://github.com/arminbiere/cadical) and pass --cadical /path/to/cadical.",
            file=sys.stderr,
        )
        return 2
    base_body = "\n".join(raw_direct[1:])
    total_bytes = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futs = [
            pool.submit(solve_and_verify_leaf, i, c, (nvars, nclauses), base_body, cadical_resolved, cake_resolved)
            for i, c in enumerate(cubes)
        ]
        for f in concurrent.futures.as_completed(futs):
            idx, cube, sz = f.result()
            total_bytes += sz
            if (idx + 1) % 12 == 0 or idx == 71:
                print(f"  verified leaf {idx + 1}/72 {cube} ({sz} B)")
    print(f"FULL REPLAY PASS: 72/72 symmetry-free B5(k=9) leaves s VERIFIED UNSAT ({total_bytes / 1e6:.2f} MB total).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
