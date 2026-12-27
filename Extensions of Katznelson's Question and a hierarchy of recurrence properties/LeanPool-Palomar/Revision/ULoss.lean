module
public import Revision.UTube
public import Revision.USection

/-! A simultaneous positive fiber intersection by adding the individual losses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Sections
open TopologicalSpace
open scoped ENNReal

variable {K : Type} [Group K] [MeasurableSpace K] [MeasurableMul K]
    {ν : Measure K} [ν.IsMulLeftInvariant]

theorem union_loss {I : Type} [Fintype I] {C O : Set K} {δ : ℝ≥0∞}
    (hc : (Fintype.card I : ℝ≥0∞) * δ < ν C) (k : I → K) (D : I → Set K)
    (hm : ∀ i, ∀ x ∈ C, k i * x ∈ O) (hl : ∀ i, ν (O \ D i) < δ)
    {S : Set K} (h : ∀ x, (∀ i, k i * x ∈ D i) → x ∈ S) : 0 < ν S := by
  let B i := (fun x => k i * x) ⁻¹' (O \ D i)
  have hb (i : I) : ν (B i) ≤ δ := by
    unfold B
    rw [measure_preimage_mul]
    exact (hl i).le
  have hU : ν (⋃ i ∈ Finset.univ, B i) < ν C := by
    refine lt_of_le_of_lt ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i _ => hb i)) ?_
    simpa using hc

  have ht : C ⊆ S ∪ (⋃ i ∈ Finset.univ, B i) := by
    intro x hx
    by_cases hy : ∀ i, k i * x ∈ D i
    · exact Or.inl (h x hy)
    push Not at hy
    obtain ⟨i,hi⟩ := hy
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hm i x hx,hi⟩)
  by_contra! hz
  have hh := (measure_mono (μ:=ν) ht).trans (measure_union_le _ _)
  rw [nonpos_iff_eq_zero.mp hz,zero_add] at hh
  exact hU.not_ge hh


end Sections

end Katznelson.Lifting
end
