import Mathlib

open MeasureTheory

/-- Monotone points of the unit cube, as in the definition of the order polytope. -/
def AiresKahnVariance.polytope (P : Type*) [PartialOrder P] : Set (P → ℝ) :=
  {z | Monotone z ∧ ∀ y, z y ∈ Set.Icc 0 1}

/-- The law obtained by normalizing volume on the full order polytope. -/
noncomputable def AiresKahnVariance.uniformVolume (P : Type*) [Fintype P] [PartialOrder P] :
    Measure (P → ℝ) :=
  let K := AiresKahnVariance.polytope P
  (volume K)⁻¹ • volume.restrict K

/-- The maximum strict predecessor coordinate with the default 0. -/
noncomputable def AiresKahnVariance.lower {P : Type*} [Fintype P] [PartialOrder P]
    (x : P) (z : P → ℝ) : ℝ := by
  classical
  exact (Finset.univ : Finset (Option {y : P // y < x})).sup'
    ⟨none, Finset.mem_univ _⟩
    (fun
      | none => 0
      | some y => z y.val)

/-- The minimum strict successor coordinate with the default 1. -/
noncomputable def AiresKahnVariance.upper {P : Type*} [Fintype P] [PartialOrder P]
    (x : P) (z : P → ℝ) : ℝ := by
  classical
  exact (Finset.univ : Finset (Option {y : P // x < y})).inf'
    ⟨none, Finset.mem_univ _⟩
    (fun
      | none => 1
      | some y => z y.val)

noncomputable def AiresKahnVariance.window {P : Type*} [Fintype P] [PartialOrder P]
    (x : P) (z : P → ℝ) : ℝ :=
  AiresKahnVariance.upper x z - AiresKahnVariance.lower x z

/-- Aires and Kahn, Conjecture 12.8, equation (66). -/
def wishpool_target_prop : Prop :=
  ∀ (P : Type*) [Fintype P] [PartialOrder P] (x : P),
    let μ := AiresKahnVariance.uniformVolume P
    let H := ∫ z, z x ∂μ
    let W := ∫ z, AiresKahnVariance.window x z ∂μ
    ProbabilityTheory.variance (fun z => z x) μ ≤ W * H * (1 - H) / (2 + W)
