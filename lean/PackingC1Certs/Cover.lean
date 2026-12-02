import PackingC1Certs.Direct

namespace PackingC1Certs

open Std.Sat

abbrev Cube := List (Nat × Bool)

def cubeUnits (c : Cube) : CNF Nat := ⟨(c.map fun l => [l]).toArray⟩

def coverCNF (cubes : List Cube) : CNF Nat :=
  ⟨(cubes.map fun c => c.map fun l => (l.1, !l.2)).toArray⟩

theorem cover_split_unsat_sound (F : CNF Nat) (cubes : List Cube)
    (cover : (F ++ coverCNF cubes).Unsat)
    (leaves : ∀ c ∈ cubes, (F ++ cubeUnits c).Unsat) : F.Unsat := by
  intro a
  apply eq_false_of_ne_true
  intro hf
  have hcover := cover a
  rw [CNF.eval_append, hf, Bool.true_and] at hcover
  have hx : ∃ c ∈ cubes, ∀ l ∈ c, a l.1 = l.2 := by
    by_cases he : ∃ c ∈ cubes, ∀ l ∈ c, a l.1 = l.2
    · exact he
    exfalso
    have ht : (coverCNF cubes).eval a = true := by
      simp only [coverCNF, CNF.eval, Array.all_eq_true_iff_forall_mem, List.mem_toArray]
      intro clause hm
      obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hm
      have hfail : ¬∀ l ∈ c, a l.1 = l.2 := fun h => he ⟨c, hmem, h⟩
      have hmismatch : ∃ l ∈ c, a l.1 ≠ l.2 := by
        by_cases h : ∃ l ∈ c, a l.1 ≠ l.2
        · exact h
        exfalso
        exact hfail (fun l hl => Classical.byContradiction (fun hne => h ⟨l, hl, hne⟩))
      obtain ⟨l, hl, hne⟩ := hmismatch
      exact List.any_eq_true.mpr ⟨(l.1, !l.2), List.mem_map.mpr ⟨l, hl, rfl⟩,
        by cases h : l.2 <;> cases h' : a l.1 <;> simp_all⟩
    rw [hcover] at ht
    contradiction
  obtain ⟨c, hc, hholds⟩ := hx
  have hleaf := leaves c hc a
  rw [CNF.eval_append, hf, Bool.true_and] at hleaf
  have ht : (cubeUnits c).eval a = true := by
    simp only [cubeUnits, CNF.eval, Array.all_eq_true_iff_forall_mem, List.mem_toArray]
    intro clause hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    simp [hholds l hl]
  rw [hleaf] at ht
  contradiction

def b5_k9_direct : CNF Nat := directCNF (triBall 5).toArray distS2 9

def b5_k9_cubes : List Cube :=
  (List.range 9).flatMap fun a =>
    (List.range 9).filterMap fun b =>
      if a = b then none else some [(405 + a, true), (504 + b, true)]

theorem b5_k9_direct_sound {color : TriVert → Nat}
    (h : IsBallColoring 5 distS2 9 color) :
    ∃ assignment, b5_k9_direct.Sat assignment :=
  validBallColoring_satisfies_cnf h

theorem b5_k9_cover_tautology_unsat : (b5_k9_direct ++ coverCNF b5_k9_cubes).Unsat := by
  intro a
  apply eq_false_of_ne_true
  intro ht
  obtain ⟨hf, hcover⟩ := Bool.and_eq_true_iff.mp (CNF.eval_append a _ _ ▸ ht)
  have eval (cl : CNF.Clause Nat) (hm : cl ∈ b5_k9_direct.clauses) : cl.eval a = true :=
    Array.all_eq_true_iff_forall_mem.mp hf cl hm
  have choose (i : Nat) (hi : i < (triBall 5).toArray.size) :
      ∃ c < 9, a (i * 9 + c) = true := by
    have ht := eval _ (directCNF_colorClause (d := distS2) (k := 9) hi)
    obtain ⟨l, hl, ht⟩ := List.any_eq_true.mp ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    exact ⟨c, List.mem_range.mp hc, by simpa using ht⟩
  obtain ⟨c, hc, h1⟩ := choose 45 (by decide)
  obtain ⟨e, he, h2⟩ := choose 56 (by decide)
  have hne : c ≠ e := by
    intro h
    subst e
    have hclose : triDist (triBall 5).toArray[45]! (triBall 5).toArray[56]! = 1 := by rfl
    have hp := eval _ (directCNF_distanceClause
      (vs := (triBall 5).toArray) (d := distS2) (i := 45) (j := 56) (k := 9) (c := c)
      (by decide) (by decide) hc (by decide)
      (by rw [hclose]; unfold distS2; omega))
    simp [h1, h2] at hp
  have hm : [(405 + c, true), (504 + e, true)] ∈ b5_k9_cubes := by
    exact List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, List.mem_filterMap.mpr
      ⟨e, List.mem_range.mpr he, by simp [hne]⟩⟩
  have hnot : [(405 + c, false), (504 + e, false)] ∈ (coverCNF b5_k9_cubes).clauses :=
    List.mem_toArray.mpr (List.mem_map.mpr ⟨_, hm, rfl⟩)
  have hp := Array.all_eq_true_iff_forall_mem.mp hcover _ hnot
  change a (405 + c) = true at h1
  change a (504 + e) = true at h2
  simp [h1, h2] at hp

theorem b5_k9_direct_unsat_of_leaves
    (h : ∀ c ∈ b5_k9_cubes, (b5_k9_direct ++ cubeUnits c).Unsat) : b5_k9_direct.Unsat :=
  cover_split_unsat_sound _ _ b5_k9_cover_tautology_unsat h

theorem b5_k9_no_coloring_of_leaves
    (h : ∀ c ∈ b5_k9_cubes, (b5_k9_direct ++ cubeUnits c).Unsat) :
    ¬ ∃ color, IsBallColoring 5 distS2 9 color := by
  rintro ⟨color, hc⟩
  obtain ⟨a, ha⟩ := b5_k9_direct_sound hc
  exact Bool.noConfusion ((b5_k9_direct_unsat_of_leaves h a).symm.trans ha)

end PackingC1Certs
