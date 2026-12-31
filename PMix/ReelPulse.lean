module

public import PMix.ReelKey

/-! # The change of clock under one step -/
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

theorem read_pulse (x : B.Space) (t : ℝ) :
    B.read (B.pulse t x) = (A.Frame (B.chart x)).V.together.move t (B.read x) :=
  B.read_put _ _

theorem read_back (x : B.Space) :
    B.read (B.back x) = B.roll (B.key x) (B.read x) := B.read_put _ _

theorem back_pulse (x : B.Space) (t : ℝ) :
    B.back (B.pulse t x) =
    B.pulse ((B.chart (B.back x)).val.2.1⁻¹*t) (B.back x) := by
  let v := B.state (B.step.symm (B.key x))
  let F := A.returns (B.prev (B.key x))
  change B.atKey (B.step.symm (B.key x)) (B.roll (B.key x) (B.read (B.pulse t x))) =
    B.atKey (B.step.symm (B.key x))
      ((A.Frame v).V.together.move (v.val.2.1⁻¹*t) (B.read (B.back x)))
  rw [B.read_pulse,B.read_back]
  refine congrArg (B.atKey _) (Prod.ext ?_ ?_)
  · exact F.vertical (A.Frame v) (A.Frame (B.chart x)) t (B.read x).1
  exact F.vertical (A.Frame v) (A.Frame (B.chart x)) t (B.read x).2

theorem forward_pulse (x : B.Space) (t : ℝ) :
    B.advance (B.pulse t x) = B.pulse ((B.chart x).val.2.1*t) (B.advance x) := by
  apply B.bij.injective
  rw [B.ba,B.back_pulse,B.ba,inv_mul_cancel_left₀ (A.ratio (B.chart x)).1.ne']

end Reel
end PMix.Reversal.Atlas
