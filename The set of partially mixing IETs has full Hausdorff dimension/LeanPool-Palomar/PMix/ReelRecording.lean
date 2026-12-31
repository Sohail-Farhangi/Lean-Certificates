module

public import PMix.ReelWhen
public import PMix.ReelFrame

/-! # The stationary pair model gives a recording -/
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

variable {ν : Measure B.Space}

theorem stack (x : B.Space) : A.Stacks B.chart B.view (B.level 1) x := by
  have h (z : B.Space) : A.Unpacks (B.chart (B.back z)) (B.chart z) (B.view (B.back z))
      (B.view z) := (B.read_back z).symm
  rw [B.lone]
  simpa only [Admitted.Stacks,B.ba] using h (B.advance x)

theorem recoding :
    A.Recording ν B.key B.level B.switch B.chart B.view B.whenAt := by
  refine ⟨B.mchart,B.mview,fun x y h ↦ congrArg B.state h,?_,?_,?_,?_,.of_forall B.stack⟩
  · intro i x y h
    exact congrArg (fun y ↦ (B.pulse_time i y).choose) h
  · exact fun q ↦ ⟨(0,q),fun x ↦ (B.pulse_time (0,q) (B.key x)).choose_spec.1 rfl⟩
  · intro i
    refine .of_forall fun x ↦ ?_
    unfold Admitted.Acts
    rw [B.pulse_real]
    exact (B.read_pulse _ _).symm
  refine .of_forall fun x ↦ ?_
  rw [B.lone,chart,chart,B.key_forward]
  exact B.link _

end Reel
end PMix.Reversal.Atlas
