module

public import PMix.MarkedTests
public import PMix.PhaseTracks
public import PMix.PhaseNotTorsion

/-! # Advancing samples over a measurable state map -/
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


def evolve (g : X → U.states ω) (x : X) := U.advance (g x).val.2.2

theorem evolve_meas (hg : Measurable g) : Measurable (Function.uncurry (evolve g)) := by
  have hm : Measurable fun p : Fin U.L.m × Book (n+2) ↦ U.advance p.1 p.2 :=
    measurable_from_prod_countable_right (fun l ↦ (U.advance_cont l).measurable)
  exact hm.comp ((hg.subtype_coe.snd.snd.comp measurable_fst).prodMk measurable_snd)

theorem quotient_meas : Measurable (fun v : Book (n+2) × Book (n+2) ↦ quotient v.1 v.2) :=
  Measurable.of_eval fun c ↦ ((measurable_pi_apply c).comp measurable_fst).mul
    (Complex.continuous_conj.measurable.comp ((measurable_pi_apply c).comp measurable_snd))

variable {R : X → X} {π : Kernel X (Book (n+2))} [IsMarkovKernel π]

structure Stream (g : X → U.states ω) (R : X → X) (π : Kernel X (Book (n+2))) : Prop where
  tuned : ∀ x, ∀ᵐ z ∂π x, Tuned z
  diffuse : ∀ x, ExitNull (π x)
  push : ∀ x, MeasurePreserving (evolve g x) (π x) (π (R x))

end Admitted
end PMix.Reversal.Atlas
