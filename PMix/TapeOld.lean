module

public import PMix.DepthRecover

/-! # The original marginal is fixed on the entire history and every past limit -/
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

variable {z w : U.Tape} {b k : ℕ → ℕ} {ρ : CouplingSpace}

include A in
theorem Admitted.old_same (hz : z ∈ U.actual ω) (i : ℤ) :
    (z i).2.map Prod.snd = (z 0).2.map Prod.snd := by
  obtain ⟨b,k,_,_,ht⟩ := actual_realize hz
  have h (l : ℤ) : Tendsto
      (fun j ↦ graph (exchange (evenOrder n) (U.family.parameter ω)) (k j))
      atTop (𝓝 ((z l).2.map Prod.snd)) := by
    have hh : Tendsto (fun j ↦ recordLaw U ω ((b j:ℤ)+l).toNat (k j))
        atTop (𝓝 (z l).2) := (tendsto_pi_nhds.mp ht l).snd_nhds
    simpa only [A.record_old] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh continuous_snd
  exact tendsto_nhds_unique (h i) (h 0)

include A in
theorem Admitted.old_shadow (hz : z ∈ U.actual ω) (hw : w ∈ shadow z) :
    (w 0).2.map Prod.snd = (z 0).2.map Prod.snd := by
  obtain ⟨a,_,ht⟩ := (show MapClusterPt w atTop (past z) from hw).tendsto_subseq
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_pi_nhds.mp ht 0).snd_nhds continuous_snd
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr (fun j ↦ (A.old_same hz
    (0 + -(a j:ℤ))).symm))

end PMix.Reversal.Atlas
