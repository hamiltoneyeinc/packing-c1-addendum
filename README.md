# Triangular-Grid Packing Coloring — `v1.1.1` Symmetry-Free Audit Addendum (`packing-c1-addendum`)

[![Zenodo DOI](https://img.shields.io/badge/Zenodo-10.5281%2Fzenodo.24596307-blue.svg)](https://doi.org/10.5281/zenodo.24596307)

Soundness and clause-provenance addendum (`v1.1.1`) supplementing [`triangular-grid-packing-certs` (`v1.0.0`)](https://github.com/hamiltoneyeinc/triangular-grid-packing-certs) (Zenodo [`10.5281/zenodo.24570796`](https://doi.org/10.5281/zenodo.24570796)).

For the **2-quasi-packing sequence** $S_2 = (1, 1, 2, 3, 4, \dots)$ — that is, $s_1 = s_2 = 1$ and $s_i = i - 1$ for $i \ge 3$ (equivalently $s_i = \max(1, i - 1)$, matching `triangular-grid-packing-certs v1.0.0`) — $\chi_{S_2}(G)$ is the smallest $k$ such that $V(G)$ partitions into color classes $X_1, \dots, X_k$ where distinct vertices in $X_i$ lie at pairwise graph distance strictly greater than $s_i$.

## Scope & Honest Boundaries
1. **Complete Symmetry-Free, Dominance-Free, Aux-Variable-Free `cake_lpr` Proof of $B_5(k=9)$ ($\chi_{S_2}(B_5^{\mathcal{T}}(0)) \ge 10$):**
   - Pure direct CNF (`c1_audit/proofs/C1_B5_k9_pure_direct.cnf`, 91 vertices, 819 variables, 16,699 clauses).
   - Cover tautology (`c1_audit/proofs/C1_B5_k9_pure_cover.blrat`, 13,426 B) verified `s VERIFIED UNSAT` by `cake_lpr`.
   - All **72/72** ordered center-pair leaves $(c(0,0), c(1,0))$ solved UNSAT (`CaDiCaL 3.1.0`) and verified `s VERIFIED UNSAT` by `cake_lpr` (`1.669 GB` total binary LRAT; `92.75 s` summed `cake_lpr` wall time across 72 leaves, `42.45 s` parallel wall time on 8 cores, max single-leaf solve `30.88 s`).
2. **Wrong-Origin-Pin Negative Controls ($B_2, B_3, B_4$) — Archived Report (`c1_audit/c1_sym_audit_v2_report.json`):**
   - Because a finite ball $B_r^{\mathcal{T}}(0)$ is not vertex-transitive, pinning an arbitrary color at the origin can produce a valid UNSAT proof of the pinned formula that is **spurious as a lower bound** for the unpinned graph. Archived report `c1_audit/c1_sym_audit_v2_report.json` records constructively verified unpinned SAT alongside `cake_lpr`-verified spurious UNSAT on `B2 (k=6)` pins `3..6`, `B3 (k=8)` pin `4`, and `B4 (k=9)` pins `5..6`.
3. **Explicitly Partial / Open Boundaries (Not Claimed Complete — Archived in `c1_audit/c1_sym_audit_v2_report.json`):**
   - **`B6 (k=10)` symmetry-free proof:** Cover tautology verified `s VERIFIED UNSAT`, but under a bounded `185 s` wall-time run only **`1` leaf verified UNSAT** (`1.335 GB`), **`71` timed out**, and **`18` were unattempted** (out of 90 leaves).
   - **`B7 (k=11)` dominance clauses:** Cover tautology verified by `cake_lpr` (`0.023 s`), 100% clause decomposition of all `32,190` clauses verified, and positive satisfiability controls passed across `(r, k)` in `{(1,3), (2,6), (3,8), (4,9), (5,10), (6,11)}`, **but `B7`'s dominance and symmetry-breaking clauses do not yet have a machine-checked VeriPB/CakePB proof.**
4. **SAT Witness Interoperability Footnote (`CaDiCaL 3.1.0`):**
   - On `B5 (k=10)` (`3,587` variables, all appearing in input clauses), `CaDiCaL 3.1.0` with default `--modelalllits=false` emitted `2,509/3,587` literals (omitting `1,078` BVE-eliminated variables). Passing `--modelalllits=true` (or `--elim=false`) restored all `3,587` literals with `0` unsatisfied clauses. This affects SAT CLI witness printing only and has zero effect on UNSAT LRAT/`cake_lpr` proof soundness.

## Lean 4 Kernel Verification (`v1.2.0`, Zero Mathlib)

The standalone pure Lean 4 (`v4.33.1`, `Init` + `Std` only — zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only; **10 audited theorems** recorded in [`lean/AXIOM_AUDIT.txt`](lean/AXIOM_AUDIT.txt)) package in [`lean/`](lean/) proves:
- `b5_k9_direct_sound`: exact soundness of the 91-vertex, 819-variable, 16,699-clause pure direct CNF (`c1_audit/proofs/C1_B5_k9_pure_direct.cnf`, verified byte-for-byte against the archive);
- `b5_k9_cover_tautology_unsat`: direct Lean 4 kernel proof of the 72-clause center-pair cover tautology (`C1_B5_k9_pure_cover.cnf`);
- `cover_split_unsat_sound`, `b5_k9_direct_unsat_of_leaves`, and `b5_k9_no_coloring_of_leaves`: formal cube-and-conquer soundness reducing non-existence of any valid 9-coloring of $B_5^{\mathcal{T}}(0)$ to the 72 `cake_lpr`-verified leaf refutations.

```bash
cd lean
lake build
lake env lean AxiomAudit.lean
```

## Reproducing the $B_5(k=9)$ Cover & All 72 Leaves (Python `3.10+`)

Requires [`cake_lpr`](https://github.com/tanyongkiam/cake_lpr) for `--cover-only`, plus [`CaDiCaL`](https://github.com/arminbiere/cadical) for `--full`. Both `--cover-only` and `--full` fail closed (exit code `2`) if `cake_lpr` is missing.

```bash
# On macOS use: shasum -a 256 -c SHA256SUMS
sha256sum -c SHA256SUMS

# Hash & 72-cube extraction check only (no external binaries required)
python3 c1_audit/reproduce_b5_72leaves.py --hashes-only

# Cover proof replay (~1 s; requires cake_lpr)
python3 c1_audit/reproduce_b5_72leaves.py --cover-only --cake-lpr /path/to/cake_lpr

# Full 72/72 leaf solve + cake_lpr replay (~1 min on 4 cores; requires CaDiCaL + cake_lpr)
python3 c1_audit/reproduce_b5_72leaves.py --full --jobs 4 --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr
```

## Paper, Archive, Licenses & Contact
- Technical addendum PDF: `paper/c1_addendum.pdf`.
- Permanent Zenodo archive: [`10.5281/zenodo.24596307`](https://doi.org/10.5281/zenodo.24596307) (supplementing [`10.5281/zenodo.24570796`](https://doi.org/10.5281/zenodo.24570796)).
- Code (`c1_audit/reproduce_b5_72leaves.py`): **MIT License** (`LICENSE`).
- Proofs, JSON reports, and manuscript: **CC-BY-4.0** (`LICENSE-DATA`).
- Contact: Christopher Hamilton (`christopherhamiltonresearch@gmail.com`).
