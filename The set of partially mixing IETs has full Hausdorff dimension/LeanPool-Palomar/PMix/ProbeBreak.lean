module

public import PMix.ChartBox
public import PMix.ActualFlow
public import PMix.ProbeHits
public import PMix.ProbeMove

/-! # The mass of a varying label-height test at finite stages -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable {S : Set (Fin (n+2) × ℝ)} {k : ℕ → ℕ}
open PMix.Motion

def sampleAt (j : ℕ) (S : Set (Fin (n+2) × ℝ)) :=
  source (U.family.parameter ω) (U.scaleAt ω j) ⁻¹' (Prod.fst ⁻¹' A.chain.hits j S)

def breakAt (j k : ℕ) (S : Set (Fin (n+2) × ℝ)) :=
  dispute (actualFlow U ω j k) (A.sampleAt j S) ∩ domain (U.wAt ω j) (U.rAt ω j)

theorem msampleAt (j : ℕ) : MeasurableSet (A.sampleAt j S) :=
  ((A.chain.hits_meas j S).preimage measurable_fst).preimage (msource _)

include A in
theorem mactualFlow (j k : ℕ) : Measurable (actualFlow U ω j k) :=
  ((U.stage ω j).scan_area (U.family.normalized ω) (A.scale_pos j)).measurable.comp
    ((toss_mp (U.family.normalized ω) k).measurable.comp (msource _))

theorem mbreak (j k : ℕ) : MeasurableSet (A.breakAt j k S) :=
  (dispute_meas (A.mactualFlow j k) (A.msampleAt j)).inter (domain_meas _ _)

theorem break_mass (j k : ℕ) :
    volume.real (A.breakAt j k S) =
      moves (exchange (evenOrder n) (U.family.parameter ω)) (A.chain.hits j S) k := by
  unfold moves
  rw [← toss_dispute]
  apply scan_loss ((U.stage ω j).scan_area (U.family.normalized ω) (A.scale_pos j))
    (A.mactualFlow j k) (A.msampleAt j) (toss_mp (U.family.normalized ω) _)
  · filter_upwards [square_full] with p hp
    unfold sampleAt scaleAt roofAt
    simp only [mem_preimage,(U.stage ω j).source_scan (U.family.normalized ω) (A.scale_pos j) hp]
  filter_upwards [square_full] with p hp
  unfold actualFlow scaleAt roofAt
  rw [(U.stage ω j).source_scan (U.family.normalized ω) (A.scale_pos j) hp]

end Admitted
end PMix.Reversal.Atlas
