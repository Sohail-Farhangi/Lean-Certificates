module

public import PMix.ReelMixture
public import PMix.ReelInside

/-! # A stationary family of pair laws produces a stationary recording -/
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

variable {κ : Kernel Y Graph} [IsMarkovKernel κ] {m : Measure Y}

structure Family (m : Measure Y) (κ : Kernel Y Graph) : Prop where
  levels : MeasurePreserving B.step m m
  roll : ∀ᵐ y ∂m, MeasurePreserving (B.roll y) (B.inside κ y) (B.inside κ (B.step.symm y))
  vert : ∀ q : ℚ, ∀ᵐ y ∂m, MeasurePreserving ((A.Frame (B.state y)).V.together.move q)
    (B.inside κ y) (B.inside κ y)

theorem assembled (h : B.Family m κ) : B.Law (B.lifted κ ∘ₘ m) := by
  constructor
  · apply preserve_mix B.mback h.levels.symm
    filter_upwards [h.roll] with y hy
    have H := (B.at_preserves κ (B.step.symm y)).comp hy
    refine ⟨B.mback,?_⟩
    have he : B.back ∘ B.atKey y = B.atKey (B.step.symm y) ∘ B.roll y := funext (B.back_put y)
    rw [← (B.at_preserves κ y).map_eq,Measure.map_map B.mback (B.at_meas y),he]
    exact H.map_eq
  intro q
  apply preserve_mix (B.mpulse q) (MeasurePreserving.id m)
  filter_upwards [h.vert q] with y hy
  have H := (B.at_preserves κ y).comp hy
  refine ⟨B.mpulse q,?_⟩
  have he : B.pulse q ∘ B.atKey y =
      B.atKey y ∘ (A.Frame (B.state y)).V.together.move q := funext fun p ↦ B.pulse_at y p q
  conv_lhs => rw [← (B.at_preserves κ y).map_eq,Measure.map_map (B.mpulse q) (B.at_meas y),he]
  exact H.map_eq

end Reel
end PMix.Reversal.Atlas
