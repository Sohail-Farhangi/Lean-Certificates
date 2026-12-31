module

public import PMix.ChartMotion

/-! # Uniform separation with no displacement hypothesis -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {g : X → U.states ω} {p : X → Graph}

variable [StandardBorelSpace X] [Nonempty X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}
    {I : Type*} {T : I → X → X} {R : ℤ → X → X}
    (H : Components.Frame μ T w R) [Countable I] [MeasurableEq Y]

theorem separated_recording {τ : I → X → ℝ} (L : A.Recording μ w R T g p τ) :
    ∃ b > 0, ∀ᵐ x ∂μ,
      let C := A.Frame (g x)
      let ν := A.sampled g p H.kernel x
      A.Joining (g x) ν ∧ ((∀ᵐ q ∂ν, q.1 = q.2) ∨
        ∀ i : Fin (n+2), b < ν.real (C.clash (A.target (g x) i))) := by
  obtain ⟨ε,he,h⟩ := A.layer_motion
  obtain ⟨b,hb,hb'⟩ := A.isolated_recording H L he
  refine ⟨b,hb,?_⟩
  filter_upwards [hb'] with x hx
  refine ⟨hx.1,hx.2.imp_right fun h' i ↦ ?_⟩
  obtain ⟨hm,hl,ht⟩ := h (g x) i
  exact h' _ hm hl ht

end Admitted
end PMix.Reversal.Atlas
