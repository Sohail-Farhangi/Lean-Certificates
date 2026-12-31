module

public import PMix.MarkedDiff
public import PMix.TwistTwinsReturn
public import PMix.PhaseTracks

/-! # The measurable family of all rational-time phase tests -/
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


open PMix.Twist PMix.Sectors
variable {g : X → U.states ω} {p : X → Graph} {κ : Kernel X X} [IsMarkovKernel κ]


def trial (g : X → U.states ω) (p : X → Graph) (κ : Kernel X X) (j : ℕ) : Set (X × Book (n+2)) :=
  {a | ∀ q : ℚ, diff (A.sampled g p κ a.1) ((A.Frame (g a.1)).voice a.2 q) ≤ 1/((j:ℝ)+1)}

theorem trial_meas (hg : Measurable g) (hp : Measurable p) (j : ℕ) :
    MeasurableSet (A.trial g p κ j) := by
  rw [trial,ofPred_forall]
  exact MeasurableSet.iInter fun q ↦ measurableSet_le (A.measured_diff hg hp q) measurable_const

theorem trial_good (hp : Measurable p) {z : Book (n+2)} (hz : Tuned z) {j : ℕ} {x : X}
    (ht : (x,z) ∈ A.trial g p κ j) :
    Twist.Good (A.sampled g p κ x) ((A.Frame (g x)).voice z) (1/((j:ℝ)+1)) := by
  have := A.sampled_prob (g:=g) (κ:=κ) hp x
  exact (A.Frame (g x)).good_of_rat hz ht

end Admitted
end PMix.Reversal.Atlas
