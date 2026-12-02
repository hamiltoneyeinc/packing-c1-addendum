# Lean verification

The kernel proves the direct encoding and the cover for the archived B5, k=9 formulas. Both formulas match the DIMACS files byte for byte. The direct formula has 91 vertices, 819 variables, and 16,699 clauses. The cover adds 72 clauses.

Lean proves the cover from the two center vertices and their distance clauses. A stock LRAT replay did not complete in the kernel. The cover theorem uses the direct proof.

The lower-bound theorem takes the 72 leaf refutations as premises. The repository's cake_lpr workflow replays the leaf refutations.

Run `lake build` with Lean 4.33.1. Run `lake env lean AxiomAudit.lean` to audit the exported theorems.
