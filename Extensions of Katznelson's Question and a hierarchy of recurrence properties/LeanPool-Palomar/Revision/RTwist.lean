module
public import Revision.RReduced

/-! Cohomology of a raw cocycle with exact equations and a measurable transfer map. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


namespace Raw
variable (p : Raw Z K) (D : Set Z.Y) (u : K)
open scoped Classical

def twist (b : Z.Y → K) (hb : Measurable b) : Raw Z K where
  c := p.twisted b
  meas j := (((hb.comp (Z.mp j).measurable).inv).mul (p.meas j)).mul hb
  add i j z := by
    simp only [twisted,p.add,Z.add]
    group

omit [MetricSpace K] [BorelSpace K] [CompactSpace K] [IsTopologicalGroup K] in
theorem full : p.fits ⊤ :=
  ⟨fun _ => 1,measurable_const,fun _ => Eventually.of_forall fun _ => Subgroup.mem_top _⟩

def safe (H : Subgroup K) := {z | ∀ j, p.c j z ∈ H}

omit [MetricSpace K] [BorelSpace K] [CompactSpace K] [IsTopologicalGroup K] in
theorem safe_shift (H : Subgroup K) (z : Z.Y) (i : ℤ) :
    Z.R i z ∈ p.safe H ↔ z ∈ p.safe H := by
  have ht (w : Z.Y) (j : ℤ) (hw : w ∈ p.safe H) : Z.R j w ∈ p.safe H := by
    intro a
    have h := H.mul_mem (hw (a+j)) (H.inv_mem (hw j))
    rwa [p.add,mul_inv_cancel_right] at h
  exact ⟨fun h => by simpa only [← Z.add,neg_add_cancel,Z.zero] using ht _ (-i) h,ht z i⟩

end Raw
end Reduction

end Katznelson.Lifting
end
