module

public import PMix.MarkedStep
public import PMix.MarkedStream

/-! # A stationary family of marked histories supplies the required conditional laws -/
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

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

namespace Marked
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]


structure Play (U : Atlas n) (ω : ℕ → Fin U.L.m) {ι : Type} (M : ι → ProbabilityMeasure ℝ)
    (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] where
  step : Y ≃ᵐ Y
  run : Y → Film U ι
  cont : Continuous run
  real : ∀ y, run y ∈ actual U ω M
  shift : ∀ y, run (step y) = move 1 (run y)

namespace Play
variable (P : Play U ω M Y)

def index : U.Index ω Y where
  shift := P.step
  play y := strip (P.run y)
  cont := strip_cont.comp P.cont
  real y := strip_real (P.real y)
  next y := by rw [P.shift]; rfl

def law (i : ι) (y : Y) := (P.run y 0).2 i

omit [Countable ι] [OpensMeasurableSpace Y] in
theorem continuous_law (i : ι) : Continuous (P.law i) :=
  (continuous_apply _).comp (((continuous_apply (0:ℤ)).comp P.cont).snd)

theorem stream (i : ι) (hd : Cascade.Diffuse (M i) (U.roofAt ω)) :
    Stream P.index.node P.step (Weak.kernel (P.continuous_law i)) where
  tuned y := tuned (P.real y) i
  diffuse y := exit (P.real y) i hd
  push y := by
    refine ⟨(U.advance_cont _).measurable,?_⟩
    have h : (P.run (P.step y) 0).2 i = (P.run y 1).2 i := by rw [P.shift,move,zero_add]
    exact congrArg (fun ρ : ProbabilityMeasure (Book (n+2)) ↦ (ρ : Measure (Book (n+2))))
      ((next (P.real y) i).trans h.symm)

end Play
end Marked
end PMix.Reversal.Atlas
