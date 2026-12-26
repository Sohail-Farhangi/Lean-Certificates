module

public import IET.MassTrace
public import IET.MassErgodic
public import IET.MassSystem

/-! # Normalization on a positive invariant set of twists

This result packages the last step of the pairing argument. The
joint state-and-twist law need not be ergodic; ergodicity of its
first marginal is enough.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy Filter MeasureTheory Set
open scoped Matrix ComplexOrder

variable {X Y Γ ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]
  [AddCommGroup Γ] [Countable Γ] [DecidableEq Γ]
  [Fintype ι] [DecidableEq ι]
  {m : Measure (Phase Γ)} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
  [MeasureTheory.IsSeparable m]
  {η : Measure (X × Y)} [IsFiniteMeasure η]
  {R : X → X} {S : X × Y → X × Y}
  {G : (X × Y) × Phase Γ → Matrix ι ι ℂ} {H : ℝ}

/-- On the positive set defined by a measurable version of the
normalizing scalar, the delta identity holds for almost every twist.
The scalar is invariant on the whole space modulo null sets. -/
theorem normalized_delta (α : Type*) [Fintype α] [DecidableEq α]
    (hS : MeasurePreserving S η η) (hR : Ergodic R η.fst)
    (hf : ∀ᵐ z ∂η, (S z).1 = R z.1)
    (hi : ∀ i j, Integrable (fun p => G p i j) (η.prod m))
    (hps : ∀ᵐ p ∂η.prod m, (G p).PosSemidef)
    (hp : 0 < η.prod m {p | G p ≠ 0})
    (r : X × Y → Γ →+ ℝ) (hr : Measurable (fun z t => r z t))
    (ho : ∀ᵐ z ∂η, Nonempty (AtOrbit α ι m S r H (fun p => (G p).trace) z)) :
    ∃ c : X × Y → ℂ, Measurable c ∧ c =ᵐ[η] fibreMass m (fun p => (G p).trace) ∧
      (∀ᵐ z ∂η, c (S z) = c z) ∧
      (∀ᵐ x ∂η.fst, 0 < η.condKernel x {y | 0 < (c (x, y)).re}) ∧
      (∀ᵐ z ∂η, 0 < (c z).re →
        ∀ O : AtOrbit α ι m S r H (fun p => (G p).trace) z, O.Delta (c z)) := by
  obtain ⟨c, hm, hc, hpos⟩ := positive_fibres hi hps hp
  obtain ⟨hinv, hδ⟩ := delta_ae α ι hS (trace_integrable hi) r hr ho
  have he : ∀ᵐ z ∂η, c (S z) = c z := by
    filter_upwards [hc, hS.quasiMeasurePreserving.ae hc, hinv] with z hz hs h
    exact hs.trans (h.trans hz.symm)
  refine ⟨c, hm, hc, he, ?_, ?_⟩
  · let E := {z | 0 < (c z).re}
    have hE : MeasurableSet E := measurableSet_lt measurable_const
      (Complex.continuous_re.measurable.comp hm)
    apply conditional_positive hS hR hf hE _ hpos
    filter_upwards [he] with z hz
    exact propext (by simp [E, hz])
  · filter_upwards [hc, hδ] with z hz h hcz O
    rw [hz]
    apply h O
    intro h0
    rw [hz, h0, Complex.zero_re] at hcz
    exact lt_irrefl _ hcz

end IET.Mass
end
