-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.Poset.OrderPolytope.AiresKahnVariance

open MeasureTheory

private theorem lower_eq_insertionLower {P : Type*} [Fintype P] [PartialOrder P]
    (x : P) (z : P → ℝ) :
    AiresKahnVariance.lower x z = AiresKahn.insertionLower x (fun i => z i.val) := by
  classical
  have bounds (t : ℝ) : AiresKahnVariance.lower x z ≤ t ↔
      0 ≤ t ∧ ∀ y : P, y < x → z y ≤ t := by
    let value : Option {y : P // y < x} → ℝ := fun
      | none => 0
      | some y => z y.val
    change (Finset.univ : Finset (Option {y : P // y < x})).sup'
      ⟨none, Finset.mem_univ _⟩ value ≤ t ↔ _
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · exact (Finset.le_sup' (s := Finset.univ) value (Finset.mem_univ none)).trans h
      · intro y hy
        exact (Finset.le_sup' (s := Finset.univ) value
          (Finset.mem_univ (some ⟨y, hy⟩))).trans h
    · rintro ⟨hzero, hpred⟩
      apply Finset.sup'_le
      intro i _
      cases i with
      | none => exact hzero
      | some y => exact hpred y.val y.property
  have compare (t : ℝ) : AiresKahnVariance.lower x z ≤ t ↔
      AiresKahn.insertionLower x (fun i => z i.val) ≤ t := by
    rw [bounds, AiresKahn.insertionLower_le_iff]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h i hi
      exact h i.val ((AiresKahn.mem_markPred x i).1 hi)
    · intro h y hy
      let i : AiresKahn.Deletion x := ⟨y, ne_of_lt hy⟩
      exact h i ((AiresKahn.mem_markPred x i).2 hy)
  exact le_antisymm ((compare _).2 le_rfl) ((compare _).1 le_rfl)

private theorem upper_eq_insertionUpper {P : Type*} [Fintype P] [PartialOrder P]
    (x : P) (z : P → ℝ) :
    AiresKahnVariance.upper x z = AiresKahn.insertionUpper x (fun i => z i.val) := by
  classical
  have bounds (t : ℝ) : t ≤ AiresKahnVariance.upper x z ↔
      t ≤ 1 ∧ ∀ y : P, x < y → t ≤ z y := by
    let value : Option {y : P // x < y} → ℝ := fun
      | none => 1
      | some y => z y.val
    change t ≤ (Finset.univ : Finset (Option {y : P // x < y})).inf'
      ⟨none, Finset.mem_univ _⟩ value ↔ _
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · exact h.trans (Finset.inf'_le (s := Finset.univ) value (Finset.mem_univ none))
      · intro y hy
        exact h.trans (Finset.inf'_le (s := Finset.univ) value
          (Finset.mem_univ (some ⟨y, hy⟩)))
    · rintro ⟨hone, hsucc⟩
      apply Finset.le_inf'
      intro i _
      cases i with
      | none => exact hone
      | some y => exact hsucc y.val y.property
  have compare (t : ℝ) : t ≤ AiresKahnVariance.upper x z ↔
      t ≤ AiresKahn.insertionUpper x (fun i => z i.val) := by
    rw [bounds, AiresKahn.le_insertionUpper_iff]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h i hi
      exact h i.val ((AiresKahn.mem_markSucc x i).1 hi)
    · intro h y hy
      let i : AiresKahn.Deletion x := ⟨y, ne_of_gt hy⟩
      exact h i ((AiresKahn.mem_markSucc x i).2 hy)
  exact le_antisymm ((compare _).1 le_rfl) ((compare _).2 le_rfl)

theorem wishpool_solution : wishpool_target_prop := by
  intro P _ _ x
  have sameMeasure : AiresKahnVariance.uniformVolume P = AiresKahn.uniformOrderPolytope x := by
    first
    | rfl
    | simp [AiresKahnVariance.uniformVolume, AiresKahn.uniformOrderPolytope,
        AiresKahnVariance.polytope, AiresKahn.orderPolytope, Measure.restrict_apply]
  simpa only [sameMeasure, AiresKahnVariance.window, lower_eq_insertionLower,
    upper_eq_insertionUpper, AiresKahn.insertionLength] using
    (AiresKahn.airesKahn_conjecture_12_8_variance x)
