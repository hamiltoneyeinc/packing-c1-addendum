# Triangular-Grid Packing Coloring — `v1.1.0` Symmetry-Free Audit Addendum (`packing-c1-addendum`)

Soundness and clause-provenance addendum (`v1.1.0`) to [`triangular-grid-packing-certs` (`v1.0.0`)](https://github.com/hamiltoneyeinc/triangular-grid-packing-certs) (Zenodo [`10.5281/zenodo.24570796`](https://doi.org/10.5281/zenodo.24570796)).

For $S_2 = (1, 1, 2, 2, 3, 3, \dots)$ (each integer repeated twice), $\chi_{S_2}(G)$ is the smallest $k$ such that $V(G)$ partitions into color classes $X_1, \dots, X_k$ where vertices in $X_i$ lie at pairwise graph distance strictly greater than $\lceil i/2 \rceil$.

## Scope & Honest Boundaries
1. **Complete Symmetry-Free, Dominance-Free, Aux-Variable-Free `cake_lpr` Proof of $B_5(k=9)$ ($\chi_{S_2}(B_5^{\mathcal{T}}(0)) \ge 10$):**
   - Pure direct CNF (`c1_audit/proofs/C1_B5_k9_pure_direct.cnf`, 91 vertices, 819 variables, 16,699 clauses).
   - Cover tautology (`c1_audit/proofs/C1_B5_k9_pure_cover.blrat`, 13,426 B) verified `s VERIFIED UNSAT` by `cake_lpr`.
   - All **72/72** ordered center-pair leaves $(c(0,0), c(1,0))$ solved UNSAT (`CaDiCaL 3.1.0`) and verified `s VERIFIED UNSAT` by `cake_lpr` (`1.669 GB` total binary LRAT; `92.75 s` summed `cake_lpr` wall time across 72 leaves, `42.45 s` parallel wall time on 8 cores, max single-leaf solve `30.88 s`).
2. **Wrong-Origin-Pin Negative Controls ($B_2, B_3, B_4$):**
   - Because a finite ball $B_r^{\mathcal{T}}(0)$ is not vertex-transitive, pinning an arbitrary color at the origin can produce a valid UNSAT proof of the pinned formula that is **spurious as a lower bound** for the unpinned graph. We constructively verified unpinned SAT alongside `cake_lpr`-verified spurious UNSAT on `B2 (k=6)` pins `3..6`, `B3 (k=8)` pin `4`, and `B4 (k=9)` pins `5..6`.
3. **Explicitly Partial / Open Boundaries (Not Claimed Complete):**
   - **`B6 (k=10)` symmetry-free proof:** Cover tautology verified `s VERIFIED UNSAT`, but under a bounded `185 s` wall-time run only **`1` leaf verified UNSAT** (`1.335 GB`), **`71` timed out**, and **`18` were unattempted** (out of 90 leaves).
   - **`B7 (k=11)` dominance clauses:** Cover tautology verified by `cake_lpr` (`0.023 s`), 100% clause decomposition of all `32,190` clauses verified, and positive satisfiability controls passed across `(r, k)` in `{(1,3), (2,6), (3,8), (4,9), (5,10), (6,11)}`, **but `B7`'s dominance and symmetry-breaking clauses do not yet have a machine-checked VeriPB/CakePB proof.**
4. **SAT Witness Interoperability Footnote (`CaDiCaL 3.1.0`):**
   - On `B5 (k=10)` (`3,587` variables, all appearing in input clauses), `CaDiCaL 3.1.0` with default `--modelalllits=false` emitted `2,509/3,587` literals (omitting `1,078` BVE-eliminated variables). Passing `--modelalllits=true` (or `--elim=false`) restored all `3,587` literals with `0` unsatisfied clauses. This affects SAT CLI witness printing only and has zero effect on UNSAT LRAT/`cake_lpr` proof soundness.

## Reproducing the Cover & All 72 Leaves
```bash
sha256sum -c SHA256SUMS
python3 c1_audit/reproduce_b5_72leaves.py --cover-only      # instant (<1 s) cover check
python3 c1_audit/reproduce_b5_72leaves.py --full --jobs 4   # full 72/72 leaf replay
```

## Paper, Licenses & Contact
- Technical addendum PDF: `paper/c1_addendum.pdf`.
- Code (`c1_audit/reproduce_b5_72leaves.py`): **MIT License** (`LICENSE`).
- Proofs, JSON reports, and manuscript: **CC-BY-4.0** (`LICENSE-DATA`).
- Contact: Christopher Hamilton (`christopherhamiltonresearch@gmail.com`).
