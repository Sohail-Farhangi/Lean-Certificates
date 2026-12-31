module

public import PMix.PhaseShear
public import PMix.PhasePath
public import PMix.LimitPredecessor
public import PMix.ReturnSpread

/-! # The exact update of true-stage phase records -/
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

open PMix.Twist PMix.Sectors PMix.Isolation


def integerStep (U : Atlas n) (l : Fin U.L.m) := product ℤ (U.path [l])

theorem cast_step (l : Fin U.L.m) :
    (U.integerStep l).map (Int.cast : ℤ → ℝ) = U.family.A l := by
  have he : (U.integerStep l).map (Int.cast : ℤ → ℝ) = product ℝ (U.path [l]) :=
    Matrix.ext (cast_product _)
  rw [he,U.path_matrix]
  simp [multiply]

def advance (U : Atlas n) (l : Fin U.L.m) := Twist.shear (U.integerStep l)

theorem advance_cont (U : Atlas n) (l : Fin U.L.m) : Continuous (U.advance l) := shear_cont _

theorem advance_update (U : Atlas n) (ω : ℕ → Fin U.L.m) (j : ℕ) (t : ℝ) :
    U.advance (ω j) (record (U.roofAt ω j) t) = record (U.roofAt ω (j+1)) t := by
  rw [advance,shear_record,cast_step,roofAt,roofAt,one_height]

end PMix.Reversal.Atlas
