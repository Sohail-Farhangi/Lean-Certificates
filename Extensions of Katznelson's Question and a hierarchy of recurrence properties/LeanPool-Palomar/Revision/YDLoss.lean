module
public import Revision.RCore

/-! Uniform lower bound for the measure of every good section. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

namespace Sections
open TopologicalSpace
open scoped ENNReal

variable {K : Type} [Group K] [MeasurableSpace K] [MeasurableMul K]
    {ν : Measure K} [ν.IsMulLeftInvariant]

theorem reserve {I : Type} [Fintype I] {C O : Set K} {δ : ℝ≥0∞}
    (k : I → K) (D : I → Set K)
    (hm : ∀ i, ∀ x ∈ C, k i * x ∈ O) (hl : ∀ i, ν (O \ D i) < δ)
    {S : Set K} (h : ∀ x, (∀ i, k i * x ∈ D i) → x ∈ S) :
    ν C - (Fintype.card I : ℝ≥0∞) * δ ≤ ν S := by
  let B i := (fun x => k i * x) ⁻¹' (O \ D i)
  have hb (i : I) : ν (B i) ≤ δ := by
    unfold B
    rw [measure_preimage_mul]
    exact (hl i).le
  have hU : ν (⋃ i ∈ Finset.univ, B i) ≤ (Fintype.card I : ℝ≥0∞) * δ := by
    refine le_trans ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i _ => hb i)) ?_
    simp

  have ht : C ⊆ S ∪ (⋃ i ∈ Finset.univ, B i) := by
    intro x hx
    by_cases hy : ∀ i, k i * x ∈ D i
    · exact Or.inl (h x hy)
    push Not at hy
    obtain ⟨i,hi⟩ := hy
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hm i x hx,hi⟩)
  exact tsub_le_iff_right.mpr (((measure_mono ht).trans (measure_union_le _ _)).trans
    (add_le_add le_rfl hU))
end Sections

end Katznelson.Lifting
end
