module
public import Revision.UTower

/-! A relative union estimate for finitely many conditional losses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



namespace Levels
open scoped ENNReal
variable {Z Y : Process}

theorem retain {X I : Type} [MeasurableSpace X] {μ : Measure X} {C S : Set X}
    (hc : 0 < μ C) (ht : μ C ≠ ⊤) [Fintype I] (A : I → Set X)
    (hm : ∀ i, ((Fintype.card I : ℝ≥0∞) + 1)*μ (C \ A i) ≤ μ C)
    (hs : ∀ x, (∀ i, x ∈ A i) → x ∈ S) : 0 < μ S := by
  let D := ⋃ i ∈ Finset.univ, C \ A i
  have hh : ((Fintype.card I:ℝ≥0∞)+1)*μ D ≤ (Fintype.card I : ℝ≥0∞)*μ C := by
    refine le_trans (mul_le_mul_right (measure_biUnion_finset_le
      (μ:=μ) Finset.univ (fun i => C \ A i)) _) ?_
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm i)

  by_contra! hn
  have h : C ⊆ S ∪ D := by
    intro x hx
    by_cases hi : ∀ i, x ∈ A i
    · exact Or.inl (hs x hi)
    push Not at hi
    obtain ⟨i,hi⟩ := hi
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hx,hi⟩)
  have he := (measure_mono (μ:=μ) h).trans (measure_union_le _ _)
  rw [nonpos_iff_eq_zero.mp hn,zero_add] at he
  have hl := (show ((Fintype.card I:ℝ≥0∞)+1)*μ C ≤
    ((Fintype.card I:ℝ≥0∞)+1)*μ D from by gcongr).trans hh
  rw [add_one_mul] at hl
  exact (ENNReal.lt_add_right (ENNReal.mul_ne_top (by finiteness) ht) hc.ne').not_ge hl
end Levels

end Katznelson.Lifting
end
