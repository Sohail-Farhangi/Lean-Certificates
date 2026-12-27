module
public import Revision.RStep

/-! Strictifying countably many almost-everywhere cocycle equations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

namespace Reduction
variable {Z : Process} {K : Type} [Group K] [MeasurableSpace K]
  [MeasurableEq K] [MeasurableMul₂ K]

theorem strict_cocycle (c : ℤ → Z.Y → K) (hm : ∀ i, Measurable (c i))
    (ha : ∀ i j, ∀ᵐ z ∂Z.μ, c (i+j) z = c i (Z.R j z) * c j z) :
    ∃ p : Raw Z K, ∀ i, ∀ᵐ z ∂Z.μ, p.c i z = c i z := by
  classical
  let A := {z | ∀ i j, c (i+j) z = c i (Z.R j z) * c j z}
  have hA : MeasurableSet A := by
    simp only [A,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (hm _) (((hm i).comp (Z.mp j).measurable).mul (hm j))
  have full : ∀ᵐ z ∂Z.μ, z ∈ A :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (ha i)
  let B := {z | ∀ j, Z.R j z ∈ A}
  have hB : MeasurableSet B := by
    simp only [B,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => (Z.mp j).measurable hA
  have hb : ∀ᵐ z ∂Z.μ, z ∈ B :=
    ae_all_iff.mpr fun j => (Z.mp j).quasiMeasurePreserving.ae full
  have hi (z : Z.Y) (i : ℤ) : Z.R i z ∈ B ↔ z ∈ B := by
    constructor
    · intro h j
      simpa only [← Z.add,sub_add_cancel] using h (j-i)
    · intro h j
      rw [← Z.add]
      exact h _
  let d := fun i => B.piecewise (c i) (fun _ => 1)
  have hd (i j : ℤ) (z : Z.Y) : d (i+j) z = d i (Z.R j z) * d j z := by
    by_cases h : z ∈ B
    · have hz := h 0
      rw [Z.zero] at hz
      simpa only [d,Set.piecewise,hi,h,ite_true] using hz i j
    · simp [d,hi,h]
  refine ⟨⟨d,fun i => (hm i).piecewise hB measurable_const,hd⟩,fun i => ?_⟩
  filter_upwards [hb] with z hz
  exact Set.piecewise_eq_of_mem B _ _ hz

end Reduction

end Katznelson.Lifting
end
