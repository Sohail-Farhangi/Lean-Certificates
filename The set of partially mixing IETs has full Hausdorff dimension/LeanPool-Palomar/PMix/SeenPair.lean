module

public import PMix.WeakPush

/-! # Graph laws retaining a common fractional coordinate -/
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



def squareProb : ProbabilityMeasure Plane := ⟨μ.prod μ,inferInstance⟩

def observe (U : Atlas n) (ω : ℕ → Fin U.L.m) (j k : ℕ) (p : Plane) : Graph :=
  ((U.stage ω j).scan p,(U.stage ω j).scan (toss (U.family.parameter ω) k p))

def seen (U : Atlas n) (ω : ℕ → Fin U.L.m) (j k : ℕ) :=
  squareProb.map (observe U ω j k)

def panel (U : Atlas n) (ω : ℕ → Fin U.L.m) (j : ℕ) :=
  squareProb.map (U.stage ω j).scan

include A in
theorem scan_mp (j : ℕ) :
    MeasurePreserving (U.stage ω j).scan (μ.prod μ)
      (volume.restrict (domain (U.wAt ω j) (U.rAt ω j))) :=
  (U.stage ω j).scan_area (U.family.normalized ω) (A.scale_pos j)

include A

theorem obs_mp (j k : ℕ) :
    MeasurePreserving (observe U ω j k) (μ.prod μ) (seen U ω j k) :=
  ⟨(A.scan_mp j).measurable.prodMk ((A.scan_mp j).measurable.comp
    (toss_mp (U.family.normalized ω) k).measurable),rfl⟩

theorem panel_eq (j : ℕ) : (panel U ω j : Measure Plane) =
    volume.restrict (domain (U.wAt ω j) (U.rAt ω j)) := (A.scan_mp j).map_eq

end Admitted
end PMix.Reversal.Atlas
