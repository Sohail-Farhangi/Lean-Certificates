module
public import Revision.UFRetain

/-! Conditional losses leave a definite fraction of the original event. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
open scoped ENNReal
variable {Z Y : Process}

theorem retain_bound {X I : Type} [MeasurableSpace X] {μ : Measure X} {C S : Set X}
    (ht : μ C ≠ ⊤) [Fintype I] (A : I → Set X)
    (hm : ∀ i, ((Fintype.card I : ℝ≥0∞) + 1)*μ (C \ A i) ≤ μ C)
    (hs : ∀ x, (∀ i, x ∈ A i) → x ∈ S) :
    μ C ≤ ((Fintype.card I:ℝ≥0∞)+1)*μ S := by
  let D := ⋃ i ∈ Finset.univ, C \ A i
  have hh : ((Fintype.card I:ℝ≥0∞)+1)*μ D ≤ (Fintype.card I : ℝ≥0∞)*μ C := by
    refine le_trans (mul_le_mul_right (measure_biUnion_finset_le
      (μ:=μ) Finset.univ (fun i => C \ A i)) _) ?_
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm i)

  have h : C ⊆ S ∪ D := by
    intro x hx
    by_cases hi : ∀ i, x ∈ A i
    · exact Or.inl (hs x hi)
    push Not at hi
    obtain ⟨i,hi⟩ := hi
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hx,hi⟩)
  have he := (measure_mono (μ:=μ) h).trans (measure_union_le _ _)
  have hl := mul_le_mul_right he ((Fintype.card I:ℝ≥0∞)+1)
  rw [mul_add,add_one_mul _ (μ C),add_comm _ (μ C)] at hl
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by finiteness) ht)
    (hl.trans (add_le_add le_rfl hh))

end Katznelson.Lifting.Averaging.FinitePattern
end
