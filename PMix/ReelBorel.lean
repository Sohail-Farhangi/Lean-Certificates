module

public import PMix.ReelPair

/-! # Borel dependence of recoding on the full history -/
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

def pulse (t : ℝ) (x : B.Space) := B.atKey (B.key x)
  ((A.Frame (B.chart x)).V.together.move t (B.read x))

theorem mpulse (t : ℝ) : Measurable (B.pulse t) :=
  (B.mkey.prodMk ((A.canopy B.mchart).watch_up B.mview
    (measurable_const (a := t)))).subtype_mk

theorem mback : Measurable B.back := by
  have hs := B.step.symm.measurable.comp B.mkey
  have hg := B.meas.comp hs
  have hr : Measurable fun x ↦ (B.state (B.step.symm (B.key x))).val.2.1 :=
    (measurable_subtype_coe.comp hg).snd.fst
  have hp := (A.canopy B.mchart).watch B.mview
  exact (hs.prodMk (((A.canopy hg).wrap (hr.mul hp.fst.fst) (hr.inv.mul hp.fst.snd)).prodMk
    ((A.canopy hg).wrap (hr.mul hp.snd.fst) (hr.inv.mul hp.snd.snd)))).subtype_mk

end Reel
end PMix.Reversal.Atlas
