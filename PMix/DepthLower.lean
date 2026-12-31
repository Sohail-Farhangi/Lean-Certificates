module

public import PMix.DepthScale

/-! # Joint law at arbitrary depth as an image of the central law -/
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

def lowerPair (i : ℕ) := Prod.map (z.lower A i) (z.lower A i)
def lowerBoth (i : ℕ) := Prod.map (z.lowerPair A i) (id : Plane → Plane)

theorem lower_law (i : ℕ) :
    MeasurePreserving (z.lowerBoth A i) (z.law A 0) (z.law A i) := by
  induction i with
  | zero =>
    have he : z.lowerBoth A 0 = id := by
      funext q
      exact Prod.ext (Prod.ext (Return.unit (z.C A 0) q.1.1)
        (Return.unit (z.C A 0) q.1.2)) rfl
    rw [he]
    exact MeasurePreserving.id _
  | succ i ih =>
    have he : z.lowerBoth A (i+1) = Prod.map
        (Return.pairMap (z.C A (i+1)) (z.C A i) (z.step i)) (id : Plane → Plane) ∘
        z.lowerBoth A i := by
      funext q
      exact Prod.ext (Prod.ext (z.lower_succ A i q.1.1) (z.lower_succ A i q.1.2)) rfl
    rw [he]
    exact (z.step_law A i).comp ih

end Depth
end PMix.Reversal.Atlas
