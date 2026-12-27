module
public import Revision.RRestrict

/-! Every almost-everywhere subgroup reduction produces an actual subgroup-valued cocycle. -/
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

theorem realize {H : Subgroup K} (hc : IsClosed (H : Set K)) (h : p.fits H) :
    ∃ b : Z.Y → K, Measurable b ∧ ∃ q : Raw Z H,
      ∀ j, ∀ᵐ z ∂Z.μ, (q.c j z : K) = p.twisted b j z := by
  obtain ⟨b,hb,ht⟩ := h
  let f := p.twist b hb
  refine ⟨b,hb,f.down H hc,fun j => ?_⟩
  filter_upwards [ae_all_iff.mpr ht] with z hz
  have he : z ∈ f.safe H := hz
  simp only [down,inside,dite_eq_left he]
  rfl

end Raw
end Reduction

end Katznelson.Lifting
end
