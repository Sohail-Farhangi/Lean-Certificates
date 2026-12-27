module
public import Revision.RGauge
public import Revision.RStabilizer

/-! A nonconstant profile forces a cocycle into a proper closed subgroup. -/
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
variable (p : Raw Z K)

def twisted (b : Z.Y → K) (j : ℤ) (z : Z.Y) := (b (Z.R j z))⁻¹ * p.c j z * b z
def fits (H : Subgroup K) := ∃ b : Z.Y → K, Measurable b ∧
  ∀ j, ∀ᵐ z ∂Z.μ, p.twisted b j z ∈ H

end Raw

theorem Profile.reduced {p : Raw Z K} (u : Profile p) (h : Z.Ergodic) :
    ∀ᵐ w ∂Z.μ, p.fits (u.stab w) := by
  filter_upwards [u.coordinates h] with w hw
  obtain ⟨b,hb,he⟩ := hw
  refine ⟨b,hb,fun j => ?_⟩
  filter_upwards [he,(Z.mp j).quasiMeasurePreserving.ae he] with z hz ht
  intro x
  rw [Raw.twisted,mul_assoc,mul_assoc,ht,u.eq,inv_mul_cancel_left,
    ← hz,inv_mul_cancel_left]

end Reduction

end Katznelson.Lifting
end
