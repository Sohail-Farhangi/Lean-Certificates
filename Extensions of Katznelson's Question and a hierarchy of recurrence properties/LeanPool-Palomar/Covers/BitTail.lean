module
public import Covers.Dichotomy

/-! Each eventual answer is a tail event for all finite base changes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}

def yes (D : Device S) (k : ℕ) := {x : D.X | ∀ᶠ t in atTop, (profile t x).mass (bit k true) = 1}

theorem yes_meas (k : ℕ) : MeasurableSet (yes D k) := by
  have he : yes D k = ⋃ n : ℕ, ⋂ t ≥ n, {x : D.X | (profile t x).mass (bit k true) = 1} := by
    ext x
    simp [yes,eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    (isClosed_eq ((Law.eval _).comp (profile_cont t)) continuous_const).measurableSet

theorem yes_inv (k : ℕ) (g : Motion D.X) (hg : g ∈ D.L.moves) :
    g.home ⁻¹' yes D k = yes D k := by
  obtain ⟨n,a,ha,rfl⟩ := hg
  ext x
  apply eventually_congr
  filter_upwards [eventually_ge_atTop n] with i hi
  have eq : profile i ((D.L.turn n a ha).home x) = profile i x :=
    congrArg (fun z : State S => prob z) (D.L.act_st (ha:=ha) x hi)
  rw [eq]

theorem yes_agree (he : B.flow.ErgodicLaw μ) (k : ℕ) :
    ∀ᵐ x ∂(μ:Measure D.X), ∀ᵐ y ∂(μ:Measure D.X), x ∈ yes D k ↔ y ∈ yes D k := by
  rcases tail_event he (yes_meas k) (yes_inv k) with h|h
  · have hv : ∀ᵐ x ∂(μ:Measure D.X), x ∉ yes D k := by simpa [ae_iff] using h
    exact hv.mono fun _ hx => hv.mono fun _ hy => iff_of_false hx hy
  have hv : ∀ᵐ x ∂(μ:Measure D.X), x ∈ yes D k := h
  exact hv.mono fun _ hx => hv.mono fun _ hy => iff_of_true hx hy

end Katznelson.Eleven.Tempo
end
