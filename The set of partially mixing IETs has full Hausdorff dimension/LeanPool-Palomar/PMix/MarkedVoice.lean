module

public import PMix.ReadTests
public import PMix.PhaseReject

/-! # Joint measurability of the phase of a variable chart -/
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


theorem field_phase {z : X → Book (n+2)} (hg : Measurable g) (hz : Measurable z)
    (a : ∀ x, (A.Frame (g x)).Points) (hm : Measurable fun x ↦ (A.Frame (g x)).read (a x))
    (t : ℝ) : Measurable fun x ↦ (A.Frame (g x)).voice (z x) t (a x) := by
  let M := A.canopy hg
  apply mread hz
  exact mnumber M.mr ((hm.snd.add measurable_const).sub
    (M.read_up a hm measurable_const).snd)
    (fun x ↦ (M.gear x).board.indep)
    (fun x ↦ ⟨_,(M.rows x).tally_spec t (a x)⟩)

end Admitted
end PMix.Reversal.Atlas
