module

public import PMix.DepthRecover
public import PMix.GraphOneErgodic

/-! # The exact product assertion needed on the off-diagonal -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

def apart : Set Picture := {p | p.1.1 ≠ p.1.2}

theorem mapart : MeasurableSet apart :=
  (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst)).compl

def OffProduct (J : ProbabilityMeasure Picture) : Prop :=
  ((J : Measure Picture).restrict apart).map Prod.snd = (J : Measure Picture) apart • μ.prod μ

variable {J : ProbabilityMeasure Picture}

theorem OffProduct.off_null (h : OffProduct J) : OffNull J := by
  intro Z hz hn
  have he := congrArg (fun m : Measure Plane ↦ m Z) h
  rw [Measure.map_apply measurable_snd hz,Measure.restrict_apply (hz.preimage measurable_snd),
    Measure.smul_apply,smul_eq_mul,hn,mul_zero] at he
  exact he

theorem OffProduct.le (h : OffProduct J) :
    ENNReal.ofReal ((J : Measure Picture).real apart) • μ.prod μ ≤
      (J.map Prod.snd : Measure Plane) := by
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),← h]
  apply Measure.le_iff.mpr
  intro E he
  change _ ≤ (J : Measure Picture).map Prod.snd E
  rw [Measure.map_apply measurable_snd he,Measure.map_apply measurable_snd he]
  exact Measure.restrict_le_self _

end Depth
end PMix.Reversal.Atlas
