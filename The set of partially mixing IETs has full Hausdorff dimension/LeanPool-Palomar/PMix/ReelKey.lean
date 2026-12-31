module

public import PMix.ReelLevel

/-! # Tracking the underlying history through each shift -/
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

theorem key_back (x : B.Space) : B.key (B.back x) = B.step.symm (B.key x) := rfl
theorem key_forward (x : B.Space) : B.key (B.advance x) = B.step (B.key x) := by
  apply B.step.symm.injective
  rw [← B.key_back,B.ba,MeasurableEquiv.symm_apply_apply]

theorem key_pulse (t : ℝ) (x : B.Space) : B.key (B.pulse t x) = B.key x := rfl

theorem shifted_key {x z : B.Space} (h : B.key x = B.key z) (a : ℤ) :
    B.key (B.level a x) = B.key (B.level a z) := by
  induction a using RoofMap.intSteps with
  | zero => rw [B.lzero]; exact h
  | succ a ih => rw [B.lsucc,Function.comp_apply,Function.comp_apply,B.key_forward,B.key_forward,ih]
  | pred a ih => rw [B.lpred,Function.comp_apply,Function.comp_apply,B.key_back,B.key_back,ih]

theorem inverse_level (a : ℤ) (x : B.Space) : B.level (-a) (B.level a x) = x := by
  change (B.level (-a) ∘ B.level a) x = x
  rw [← B.ladd,neg_add_cancel,B.lzero]
  rfl

end Reel
end PMix.Reversal.Atlas
