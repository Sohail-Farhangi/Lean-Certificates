module
public import Revision.YDRetain

/-! A covering by finitely many good events gives a uniform bound for at least one. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
open scoped ENNReal
theorem pick {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    {A : Set Ω} {δ : ℝ≥0∞} (hd : 0 < δ) (hA : δ ≤ μ A) (W : ι → Set Ω)
    (hw : ∀ x ∈ A, ∃ i, x ∈ W i) :
    ∃ i, δ / ((Fintype.card ι:ℝ≥0∞)+1) ≤ μ (W i) := by
  classical
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero (hd.trans_le hA).ne'
  obtain ⟨i,_⟩ := hw x hx
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => μ (W i)) ⟨i,mem_univ _⟩
  have hs : A ⊆ ⋃ i ∈ Finset.univ, W i := by
    intro y hy
    obtain ⟨l,hl⟩ := hw y hy
    exact Set.mem_iUnion₂.mpr ⟨l,mem_univ _,hl⟩
  refine ⟨j,(ENNReal.div_le_iff (by positivity) (by finiteness)).mpr ?_⟩
  refine hA.trans ((measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans
    ((sum_le_sum hj).trans ?_)))
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm (μ (W j))]
  exact mul_le_mul_left (le_add_of_nonneg_right (by positivity)) _

end Katznelson.Lifting.Averaging.FinitePattern
end
