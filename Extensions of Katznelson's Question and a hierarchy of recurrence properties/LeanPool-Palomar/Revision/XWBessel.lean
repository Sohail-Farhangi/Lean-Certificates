module
public import Revision.XWVector

/-! Nonzero common mean precludes pairwise orthogonality of all shifts. The conclusion controls a positive forward difference. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : System X} {r : ℤ}

theorem overlap (v : ℕ → C(X,UnitAddCircle)) {b : ℂ} (hb : b ≠ 0)
    (he : ∀ i, ∫ x, e (v i x) ∂μ = b) :
    ∃ i j, i < j ∧ (∫ x, e (v j x - v i x) ∂μ) ≠ 0 := by
  by_contra! hn
  let w (i : ℕ) := vector μ (v i)
  have hw (i j : ℕ) (h : i < j) : inner ℂ (w i) (w j) = 0 :=
    (pair μ _ _).trans (hn i j h)
  have ho : Orthonormal ℂ w := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    split_ifs with h
    · subst j
      unfold w
      rw [pair]
      simp [e_zero]
    rcases lt_or_gt_of_ne h with h|h
    · exact hw i j h
    rw [← inner_conj_symm,hw j i h,map_zero]
  have he' (i : ℕ) : inner ℂ (w i) (vector μ 0) = (starRingEnd ℂ) b := by
    rw [← inner_conj_symm]
    simp [w,pair,he]
  have hs := (ho.inner_products_summable (vector μ 0)).tendsto_atTop_zero
  simp only [he'] at hs
  have := tendsto_nhds_unique tendsto_const_nhds hs
  simp [hb] at this


end Katznelson.Lifting.Averaging.Phase
end
