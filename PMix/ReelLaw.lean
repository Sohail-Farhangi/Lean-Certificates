module

public import PMix.ReelLevel

/-! # Invariance under conjugated rational pulses -/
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

variable {ν : Measure B.Space}

structure Law (ν : Measure B.Space) : Prop where
  levels : MeasurePreserving B.back ν ν
  vert : ∀ q : ℚ, MeasurePreserving (B.pulse q) ν ν

def switch (i : ℤ × ℚ) : B.Space → B.Space :=
  B.level (-i.1) ∘ B.pulse i.2 ∘ B.level i.1

variable [StandardBorelSpace Y]

theorem level_law (h : B.Law ν) (a : ℤ) : MeasurePreserving (B.level a) ν ν := by
  induction a using RoofMap.intSteps with
  | zero => rw [B.lzero]; exact MeasurePreserving.id _
  | succ a ih =>
    rw [B.lsucc]
    exact (show MeasurePreserving B.retreat ν ν from h.levels).symm.comp ih
  | pred a ih =>
    rw [B.lpred]
    exact h.levels.comp ih

theorem switch_law (h : B.Law ν) (i : ℤ × ℚ) : MeasurePreserving (B.switch i) ν ν :=
  (B.level_law h _).comp ((h.vert _).comp (B.level_law h _))

end Reel
end PMix.Reversal.Atlas
