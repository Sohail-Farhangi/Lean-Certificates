module

public import IET.MassOrbit
public import IET.MassReturn

/-! # The normalized convolution identity

Combining integrability on the product, scalar invariance, and marked
returns gives the delta identity almost everywhere on the nonzero
fibres. The existence of a full forward orbit certificate is the
geometric input. In particular its hypotheses contain no returns,
no normalizing scalar and no limiting convolution equation.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy IET.Prefix Filter MeasureTheory Set
open scoped Topology Matrix

variable {Γ α ι : Type*} [AddCommGroup Γ] [Countable Γ] [DecidableEq Γ]
  [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
  {m : Measure (Phase Γ)} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
  {r : ℕ → Γ →+ ℝ} {H : ℝ} {F : ℕ → Phase Γ → ℂ}

/-- The displayed formula uses the full-lattice array, with the twist
evaluated only after choosing the common finite support at each index. -/
def Orbit.Delta (O : Orbit α ι m r H F) (c : ℂ) : Prop :=
  ∀ v, (∑ᶠ a, twist O.θ a * (forwardLimit O.g O.f O.p a *
    matrixCoeff m (fun χ => c⁻¹ • O.J χ) (v - O.π a)).trace) =
      if v = 0 then 1 else 0

theorem Orbit.delta (O : Orbit α ι m r H F) {l : ℕ → ℕ} (hl : StrictMono l)
    (hr : ∀ v, Tendsto (fun n => r (l n) v) atTop (𝓝 (r 0 v)))
    (hret : Tendsto (fun n => ∫ χ, ‖F (l n) χ - F 0 χ‖ ∂m) atTop (𝓝 0))
    {c : ℂ} (hc : (∫ χ, F 0 χ ∂m) = c) (hn : c ≠ 0) :
    O.Delta c := by
  have M := O.marked hl hr hret hc hn
  have hi (i j : ι) : Integrable (fun χ => (c⁻¹ • O.J χ) i j) m :=
    (O.entries i j).const_mul _
  obtain ⟨C, hC, _, hcone, hK, hlim⟩ := O.widths.forward_data O.g O.π (r 0) O.heights
  exact (M.toReturnData O.injective hi hcone hlim).delta O.injective hC hK
    (O.normalized_strip c)

variable {Z : Type*} [MeasurableSpace Z] {η : Measure Z} [IsFiniteMeasure η]
  [MeasureTheory.IsSeparable m] {S : Z → Z}

def fibreMass (m : Measure (Phase Γ)) (G : Z × Phase Γ → ℂ) (z : Z) : ℂ :=
  ∫ χ, G (z, χ) ∂m

abbrev AtOrbit (α ι : Type*) [Fintype ι] [DecidableEq ι] (m : Measure (Phase Γ))
    (S : Z → Z) (r : Z → Γ →+ ℝ) (H : ℝ) (G : Z × Phase Γ → ℂ) (z : Z) :=
  Orbit α ι m (fun n => r (S^[n] z)) H (fun n χ => G (S^[n] z, χ))

/-- The normalizer is invariant and the delta identity holds for every
compatible orbit representation at almost every nonzero fibre. -/
theorem delta_ae (α ι : Type*) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (hS : MeasurePreserving S η η) {G : Z × Phase Γ → ℂ}
    (hi : Integrable G (η.prod m))
    (r : Z → Γ →+ ℝ) (hr : Measurable (fun z t => r z t))
    (ho : ∀ᵐ z ∂η, Nonempty (AtOrbit α ι m S r H G z)) :
    (∀ᵐ z ∂η, fibreMass m G (S z) = fibreMass m G z) ∧
    (∀ᵐ z ∂η, ∀ O : AtOrbit α ι m S r H G z, fibreMass m G z ≠ 0 →
      O.Delta (fibreMass m G z)) := by
  constructor
  · apply invariant_of_converges hS hi.integral_prod_left.aemeasurable
    filter_upwards [ho] with z hz
    exact hz.some.converges
  · filter_upwards [return_integrable hS hr hi] with z hz O hn
    obtain ⟨l, hl, hclock, hret⟩ := hz
    exact O.delta hl hclock hret rfl hn

end IET.Mass
end
