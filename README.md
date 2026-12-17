# Symmetry-Free Verification of $B_5(k=9)$, Wrong-Origin Negative Controls, and Clause Provenance for Triangular-Grid Packing Lower Bounds

**Author:** Christopher Hamilton (Independent Researcher, ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615))  
**Contact:** `christopherhamiltonresearch@gmail.com`  
**Zenodo DOI (`v1.3.0`):** [`10.5281/zenodo.25334758`](https://doi.org/10.5281/zenodo.25334758) (Concept DOI: [`10.5281/zenodo.24596307`](https://doi.org/10.5281/zenodo.24596307); previous `v1.2.0`: [`10.5281/zenodo.24755032`](https://doi.org/10.5281/zenodo.24755032))  
**Preprint PDF (11 pages, v1.3.0):** [`paper/c1_addendum.pdf`](paper/c1_addendum.pdf) (SHA-256 `6219cb78050c15458ae762846550c8461a1336bbde3c80bf513f81f0774073bb`; [LaTeX source](paper/c1_addendum.tex), [bibliography](paper/references.bib), [figure script](paper/make_figures.py))  
**Parent Release:** [`triangular-grid-packing-certs`](https://github.com/hamiltoneyeinc/triangular-grid-packing-certs) (Concept DOI [`10.5281/zenodo.24570795`](https://doi.org/10.5281/zenodo.24570795))

## Abstract

An S_2-packing coloring of the triangular lattice requires distinct vertices of color i to lie at distance greater than max(1,i-1). Lower bounds for such colorings come from unsatisfiability proofs on finite balls B_r. Symmetry-breaking clauses in those formulas add assumptions that the proof checker does not verify. This paper removes the assumptions for B_5 and records where they remain. First, the direct formula for nine colors on B_5 has 819 variables and 16,699 clauses, with no symmetry-breaking or dominance clauses and no auxiliary variables. Splitting on the colors of two central vertices gives 72 cases. The verified checker cake_lpr accepted all 72 refutations and the proof that the cases are exhaustive, so B_5 needs at least ten colors. Second, ten audited Lean 4 theorems prove that the formula and the split are sound, and they reduce the bound to the 72 refutations. Third, controls on B_2, B_3 and B_4 show that fixing a color at the origin can turn a satisfiable formula into an unsatisfiable one. Fourth, an audit assigns all 32,190 clauses of the B_7 formula to five families. Two boundaries stay open. The symmetry-free run for ten colors on B_6 verified only 1 of 90 cases, and the dominance and symmetry clauses of B_7 have no machine-checked proof.

## Scope & Honest Boundaries

1. **Complete Symmetry-Free, Dominance-Free, Aux-Variable-Free `cake_lpr` Proof of $B_5(k=9)$ ($\chi_{S_2}(B_5^{\mathcal{T}}(0)) \ge 10$):**
   - Pure direct CNF (`c1_audit/proofs/C1_B5_k9_pure_direct.cnf`, 91 vertices, 819 variables, 16,699 clauses; SHA-256 `a803771a...47a0ab9`).
   - Cover tautology (`c1_audit/proofs/C1_B5_k9_pure_cover.blrat`, 13,426 B) verified `s VERIFIED UNSAT` by `cake_lpr`.
   - All **72/72** ordered center-pair leaves $(c(0,0), c(1,0))$ solved UNSAT (`CaDiCaL 3.1.0`) and verified `s VERIFIED UNSAT` by `cake_lpr` (`1,669,098,520` B total binary LRAT; `230.435 s` summed solver time, `92.750 s` summed `cake_lpr` time, `42.451 s` elapsed wall time, max single-leaf solve `30.877 s`; recorded in [`c1_audit/reports/c1_sym_audit_v2_report.json`](c1_audit/reports/c1_sym_audit_v2_report.json)).
2. **Wrong-Origin-Pin Negative Controls ($B_2, B_3, B_4$):**
   - Recorded in [`c1_audit/reports/c1_sym_audit_v2_report.json`](c1_audit/reports/c1_sym_audit_v2_report.json): constructive unpinned SAT alongside `cake_lpr`-verified spurious UNSAT on `B2 (k=6)` pins `3..6`, `B3 (k=8)` pin `4`, and `B4 (k=9)` pins `5..6`.
3. **Explicitly Partial / Open Boundaries:**
   - **`B6 (k=10)` symmetry-free run:** Cover tautology verified `s VERIFIED UNSAT`, but under a bounded `185.002 s` elapsed run only **1 of 90** leaves was verified UNSAT (`71` timed out or skipped; `18` unclassified without a separate recorded status in the report; `1,334,709,603` B total proof size across cases where the solver reported UNSAT).
   - **`B7 (k=11)` dominance and symmetry clauses:** Cover tautology accepted by `cake_lpr` (`0.023 s` in the v2 report), clause provenance assigns all `32,190` clauses to five families, and [`c1_audit/reports/equisat_verify.json`](c1_audit/reports/equisat_verify.json) verifies all six positive satisfiability controls `(r, k)` in `{(1,3), (2,6), (3,8), (4,9), (5,10), (6,11)}`, **but `B7`'s 507 dominance and 7,165 symmetry-breaking clauses do not yet have a machine-checked VeriPB/CakePB proof.**
4. **SAT Witness Interoperability Footnote (`CaDiCaL 3.1.0`):**
   - On `B5 (k=10)` (`3,587` variables), `CaDiCaL 3.1.0` with default `--modelalllits=false` emitted `2,509/3,587` literals (omitting `1,078` BVE-eliminated variables). Passing `--modelalllits=true` restored all `3,587` literals with `0` unsatisfied clauses ([`c1_audit/reports/equisat_verify.json`](c1_audit/reports/equisat_verify.json)). This affects SAT CLI witness printing only and has zero effect on UNSAT LRAT/`cake_lpr` proof soundness.

## Lean 4 Kernel Verification (Zero Mathlib)

The standalone pure Lean 4 (`v4.33.1`, `Init` + `Std` only, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms `[propext, Quot.sound]` plus `Classical.choice` on 3 theorems; **10 audited theorems** recorded in [`lean/AXIOM_AUDIT.txt`](lean/AXIOM_AUDIT.txt)) package in [`lean/`](lean/) proves:
- `b5_k9_direct_sound`: exact soundness of the 91-vertex, 819-variable, 16,699-clause pure direct CNF (`c1_audit/proofs/C1_B5_k9_pure_direct.cnf`; `paper/make_figures.py` compares its standalone Python transcription of the Lean formula definition byte-for-byte against the archived DIMACS files, while agreement between that transcription and the Lean definition remains a separate assumption);
- `b5_k9_cover_tautology_unsat`: direct Lean 4 kernel proof of the 72-clause center-pair cover tautology (`C1_B5_k9_pure_cover.cnf`);
- `cover_split_unsat_sound`, `b5_k9_direct_unsat_of_leaves`, and `b5_k9_no_coloring_of_leaves`: formal cube-and-conquer soundness reducing non-existence of any valid 9-coloring of $B_5^{\mathcal{T}}(0)$ to the 72 `cake_lpr`-verified leaf refutations.

```bash
cd lean
lake build
lake env lean AxiomAudit.lean
```

## Reproducing the $B_5(k=9)$ Cover, Figures, and 72 Leaves (Python `3.10+`)

```bash
sha256sum -c --strict SHA256SUMS
python3 c1_audit/reproduce_b5_72leaves.py --hashes-only

# Cover proof replay (~1 s; requires cake_lpr)
cake_lpr --CML_HEAP_SIZE=1536 --CML_STACK_SIZE=256 \
  c1_audit/proofs/C1_B5_k9_pure_cover.cnf \
  c1_audit/proofs/C1_B5_k9_pure_cover.blrat

# Full 72/72 leaf solve + cake_lpr replay (~81 s on 4 workers at ideal utilization; requires CaDiCaL + cake_lpr)
python3 c1_audit/reproduce_b5_72leaves.py --full --jobs 4 --cadical /path/to/cadical --cake-lpr /path/to/cake_lpr

# Figures (requires matplotlib with Liberation Sans and DejaVu Sans) and deterministic manuscript build
python3 paper/make_figures.py
(cd paper && export SOURCE_DATE_EPOCH=1797465600 && pdflatex c1_addendum && bibtex c1_addendum && pdflatex c1_addendum && pdflatex c1_addendum)
```

## Release History

- **v1.3.0** (2026-12-17, `10.5281/zenodo.25334758`): Upgrades `paper/c1_addendum.pdf` to Rule 18 house style (11 pages, two pure vector figures via `paper/make_figures.py`), documents the 10 audited Lean 4 theorems, and records all forensic corrections in Table 7 while preserving all v1.2.0 proofs, reports, Lean files, and scripts byte-for-byte.
- **v1.2.0** (2026-11-30, `10.5281/zenodo.24755032`): Added standalone zero-Mathlib Lean 4 package (`lean/PackingC1Certs`).
- **v1.1.1** (2026-11-27, `10.5281/zenodo.24598982`): Second release of the addendum.
- **v1.1.0** (2026-11-27, `10.5281/zenodo.24596308`): First release.

## Licenses & Contact

- **Code and Lean 4 package (`c1_audit/reproduce_b5_72leaves.py`, `lean/`, `paper/make_figures.py`):** MIT License ([LICENSE](LICENSE)).
- **Proofs, JSON reports, and manuscript (`paper/c1_addendum.pdf`):** CC-BY-4.0 ([LICENSE-DATA](LICENSE-DATA)).
- **Contact:** Christopher Hamilton (`christopherhamiltonresearch@gmail.com`).

## Citation (BibTeX)

```bibtex
@software{hamilton2026packingc1,
  author  = {Hamilton, Christopher},
  title   = {Symmetry-Free Verification of {$B_5(k=9)$}, Wrong-Origin Negative Controls, and Clause Provenance for Triangular-Grid Packing Lower Bounds},
  year    = {2026},
  version = {1.3.0},
  doi     = {10.5281/zenodo.25334758},
  url     = {https://github.com/hamiltoneyeinc/packing-c1-addendum}
}
```
