module

public import PMix.DepthAlign

/-! # Attaining the union of the same-floor events -/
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

theorem agree_attained {t : ℝ} (ht : 0 < t) :
    AttainsNear (exchange (evenOrder n) (U.family.parameter ω))
      ((z.C A 0).area.real (z.agree A t)) := by
  have hσ : IsProbabilityMeasure (z.C A 0).area := A.probability _
  have hd := (ENNReal.tendsto_toReal (measure_ne_top (z.C A 0).area _)).comp
    (tendsto_measure_iUnion_atTop (μ := (z.C A 0).area) (z.agree_mono A t))
  intro r hr
  obtain ⟨i,hi⟩ := (hd.eventually (lt_mem_nhds hr)).exists
  change r < (z.C A 0).area.real (z.agreeAt A t i) at hi
  rw [agreeAt,(z.lower_mp A i).measureReal_preimage (A.maligned _ _).nullMeasurableSet] at hi
  have hu : MapClusterPt (z.state i).val atTop (U.cell ω) := (z.state i).property
  obtain ⟨b,hb,h⟩ := hu.tendsto_subseq
  exact A.attain_aligned (u := z.state i) (mul_pos (inv_pos.mpr (z.down A i).pos) ht)
    hb.tendsto_atTop h r hi

end Depth
end PMix.Reversal.Atlas
