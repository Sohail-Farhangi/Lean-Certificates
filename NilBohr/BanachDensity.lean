module

public import NilBohr.SequenceDensity

/-!
# Additive upper Banach density and supremum-family density bridges

The additive definition is the usual limsup, over interval lengths, of the
supremum of relative counts over all translated intervals. The general
supremum-family result also applies to a nonempty family of finite-set
sequences. It does not assert a construction of multiplicative Følner
sequences or an equivalence with invariant means.
-/

@[expose] public section
noncomputable section

namespace NilBohr.BanachDensity

open GeneralDensity SequenceDensity Filter

/-- Relative count on `{a+1,...,a+N}`. -/
def intervalRatio (A : Set ℕ) (N a : ℕ) : ℝ :=
  ratio (fun _ => Finset.Icc (a + 1) (a + N)) A 0

theorem intervalRatio_nonneg (A : Set ℕ) (N a : ℕ) :
    0 ≤ intervalRatio A N a := ratio_nonneg _ _ _

theorem intervalRatio_le_one (A : Set ℕ) (N a : ℕ) :
    intervalRatio A N a ≤ 1 := ratio_le_one _ _ _

theorem intervalRatio_zero (A : Set ℕ) (N : ℕ) :
    intervalRatio A N 0 = densityRatio A N := by
  simp [intervalRatio, ratio, densityRatio, Nat.card_Icc]

def intervalSup (A : Set ℕ) (N : ℕ) : ℝ := ⨆ a : ℕ, intervalRatio A N a

theorem intervalRatio_le_sup (A : Set ℕ) (N a : ℕ) :
    intervalRatio A N a ≤ intervalSup A N :=
  le_ciSup ⟨1, by rintro _ ⟨b, rfl⟩; exact intervalRatio_le_one A N b⟩ a

theorem intervalSup_nonneg (A : Set ℕ) (N : ℕ) :
    0 ≤ intervalSup A N :=
  (intervalRatio_nonneg A N 0).trans (intervalRatio_le_sup A N 0)

theorem intervalSup_le_one (A : Set ℕ) (N : ℕ) :
    intervalSup A N ≤ 1 := ciSup_le (intervalRatio_le_one A N)

/-- Additive upper Banach density, using translated intervals of length N. -/
def upperAdditiveBanachDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (intervalSup A) Filter.atTop

theorem upperDensity_le_upperAdditiveBanachDensity (A : Set ℕ) :
    upperDensity A ≤ upperAdditiveBanachDensity A := by
  apply Filter.limsup_le_limsup
  · exact Filter.Eventually.of_forall fun N => by
      rw [← intervalRatio_zero A N]
      exact intervalRatio_le_sup A N 0
  · exact (Filter.isBoundedUnder_of ⟨0, densityRatio_nonneg A⟩).isCoboundedUnder_le
  · exact Filter.isBoundedUnder_of ⟨1, intervalSup_le_one A⟩

/-- Domination preserves precisely the complement property needed here. -/
theorem complementDensityProperty_mono
    (d₁ d₂ : Set ℕ → ℝ) (h₁ : ComplementDensityProperty d₁)
    (hdom : ∀ A, d₁ A ≤ d₂ A) : ComplementDensityProperty d₂ := by
  intro r hr c
  obtain ⟨e, he⟩ := h₁ r hr c
  exact ⟨e, he.trans (hdom _)⟩

theorem upperAdditiveBanachDensity_complementDensityProperty :
    ComplementDensityProperty upperAdditiveBanachDensity :=
  complementDensityProperty_mono upperDensity upperAdditiveBanachDensity
    upperDensity_complementDensityProperty upperDensity_le_upperAdditiveBanachDensity

theorem densityLargeFor_additiveBanach_nilBohrRecurrent
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor upperAdditiveBanachDensity S δ) : NilBohrRecurrent S :=
  densityLargeFor_nilBohrRecurrent upperAdditiveBanachDensity
    upperAdditiveBanachDensity_complementDensityProperty hδpos hδone hS

/-- Upper density as a supremum over an indexed family of finite-set sequences.
Nonemptiness and nonempty samples are hypotheses of the following theorem. -/
def familyUpperDensity {ι : Type*} (F : ι → ℕ → Finset ℕ) (A : Set ℕ) : ℝ :=
  ⨆ i, upperDensityAlong (F i) A

theorem upperDensityAlong_le_one (F : ℕ → Finset ℕ) (A : Set ℕ) :
    upperDensityAlong F A ≤ 1 := by
  apply Filter.limsup_le_of_le
  · exact (Filter.isBoundedUnder_of ⟨0, ratio_nonneg F A⟩).isCoboundedUnder_le
  · exact Filter.Eventually.of_forall (ratio_le_one F A)

theorem familyUpperDensity_complementDensityProperty
    {ι : Type*} [Nonempty ι] (F : ι → ℕ → Finset ℕ)
    (hF : ∀ i N, (F i N).Nonempty) :
    ComplementDensityProperty (familyUpperDensity F) := by
  let i : ι := Classical.choice inferInstance
  apply complementDensityProperty_mono (upperDensityAlong (F i))
    (familyUpperDensity F) (upperDensityAlong_complementDensityProperty (F i) (hF i))
  intro A
  change upperDensityAlong (F i) A ≤ ⨆ j, upperDensityAlong (F j) A
  exact le_ciSup (f := fun j => upperDensityAlong (F j) A)
    ⟨1, by rintro _ ⟨j, rfl⟩; exact upperDensityAlong_le_one (F j) A⟩ i

theorem densityLargeFor_family_nilBohrRecurrent
    {ι : Type*} [Nonempty ι] (F : ι → ℕ → Finset ℕ)
    (hF : ∀ i N, (F i N).Nonempty)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor (familyUpperDensity F) S δ) : NilBohrRecurrent S :=
  densityLargeFor_nilBohrRecurrent (familyUpperDensity F)
    (familyUpperDensity_complementDensityProperty F hF) hδpos hδone hS

end NilBohr.BanachDensity
