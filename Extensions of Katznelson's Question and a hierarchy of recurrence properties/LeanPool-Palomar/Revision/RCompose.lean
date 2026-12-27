module
public import Revision.RTwist

/-! Composition of two measurable changes of coordinates, the second in a subgroup. -/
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

theorem composed (b : Z.Y → K) (hb : Measurable b)
    {H : Subgroup K} (q : Raw Z H)
    (he : ∀ j, ∀ᵐ z ∂Z.μ, (q.c j z : K) = p.twisted b j z)
    {J : Subgroup H} (h : q.fits J) : p.fits (J.map H.subtype) := by
  obtain ⟨d,hd,hs⟩ := h
  refine ⟨fun z => b z * (d z : K),hb.mul (measurable_subtype_coe.comp hd),fun j => ?_⟩
  filter_upwards [he j,hs j] with z hz ht
  refine ⟨q.twisted d j z,ht,?_⟩
  change ((q.twisted d j z : H) : K) = _
  simp only [twisted,Subgroup.coe_mul,Subgroup.coe_inv,hz]
  group

end Raw
end Reduction

end Katznelson.Lifting
end
