module

public import PMix.ReadTests
public import PMix.ReadTransfer

/-! # The orthogonal-flow argument applied to a projected component -/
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
variable {g : X → U.states ω} {p : X → Graph}

variable {κ : Kernel X X} [IsMarkovKernel κ] {I : Type*} {T : I → X → X}
    {x : X}

def Covaries (g : X → U.states ω) (p : X → Graph) (κ : X → Measure X)
    (T : I → X → X) (x : X) (i : I) (t : ℝ) : Prop :=
  (A.Frame (g x)).V.together.move t ∘ A.sample (g x) p =ᵐ[κ x] A.sample (g x) p ∘ T i

theorem sampled_vertical (hp : Measurable p) (hm : ∀ i, MeasurePreserving (T i) (κ x) (κ x))
    (hq : ∀ q : ℚ, ∃ i, A.Covaries g p κ T x i q) (t : ℝ) :
    MeasurePreserving ((A.Frame (g x)).V.together.move t)
      (A.sampled g p κ x) (A.sampled g p κ x) := by
  have := A.sampled_prob (g := g) (κ := κ) hp x
  refine (A.Frame (g x)).pair_of_rat (fun q ↦ ?_) t
  obtain ⟨i,hi⟩ := hq q
  exact push_motion (hm i) (A.msample _ hp) (A.msample _ hp)
    ((A.Frame (g x)).both_meas q) hi

omit [IsMarkovKernel κ] in
theorem sampled_ergodic (hp : Measurable p) (he : ErgodicLaw T (κ x))
    (ht : ∀ i, ∃ t, A.Covaries g p κ T x i t) :
    (A.Frame (g x)).VErgodic (A.sampled g p κ x) :=
  push_ergodic (U := fun t ↦ ⇑((A.Frame (g x)).V.together.move t)) (A.msample _ hp) he ht

end Admitted
end PMix.Reversal.Atlas
