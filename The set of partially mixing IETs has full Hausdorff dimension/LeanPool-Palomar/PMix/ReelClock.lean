module

public import PMix.ReelLaw
public import PMix.ReelPulse

/-! # A clock for the conjugate of every rational pulse -/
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

theorem pulse_lift (x : B.Space) (t : ℝ) (a : ℤ) :
    ∃ s : ℝ, ∀ z : B.Space, B.key z = B.key x →
      B.level a (B.pulse t z) = B.pulse s (B.level a z) := by
  induction a using RoofMap.intSteps with
  | zero => exact ⟨t,fun z _ ↦ by rw [B.lzero]; rfl⟩
  | succ a ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨(B.chart (B.level a x)).val.2.1*s,fun z h ↦ ?_⟩
    have he := congrArg B.state (B.shifted_key h a)
    rw [B.lsucc,Function.comp_apply,Function.comp_apply,hs z h,B.forward_pulse]
    change B.chart (B.level a z) = B.chart (B.level a x) at he
    rw [he]
  | pred a ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨(B.chart (B.back (B.level a x))).val.2.1⁻¹*s,fun z h ↦ ?_⟩
    have he := congrArg (B.state ∘ B.step.symm) (B.shifted_key h a)
    rw [B.lpred,Function.comp_apply,Function.comp_apply,hs z h,B.back_pulse]
    change B.chart (B.back (B.level a z)) = B.chart (B.back (B.level a x)) at he
    rw [he]

end Reel
end PMix.Reversal.Atlas
