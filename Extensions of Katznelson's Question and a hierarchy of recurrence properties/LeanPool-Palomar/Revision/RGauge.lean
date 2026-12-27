module
public import Revision.RSectionAE
public import Revision.ROrbit

/-! Coordinates in which all test profiles agree, outside one null set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


namespace Profile
variable {p : Raw Z K} (u : Profile p)

theorem coordinates (h : Z.Ergodic) : ∀ᵐ w ∂Z.μ,
    ∃ b : Z.Y → K, Measurable b ∧ ∀ᵐ z ∂Z.μ, ∀ x, u.F w ((b z)⁻¹*x) = u.F z x := by
  filter_upwards [u.orbit h] with w hw
  obtain ⟨b,hb,ht⟩ := lift_ae (u.cont_code w) u.code_meas hw
  exact ⟨b,hb,ht.mono fun z hz => u.code_eq w z (b z) hz⟩

end Profile
end Reduction

end Katznelson.Lifting
end
