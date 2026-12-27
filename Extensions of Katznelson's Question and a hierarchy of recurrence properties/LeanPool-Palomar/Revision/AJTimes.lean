module
public import Revision.AWUniform
public import Katznelson.Empirical

/-! An array with one coordinate for each polynomial, including the constant zero. Both transformations permute coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining

abbrev Path (Z : Process) := Poly → Z.Y
variable (Z : Process)

def slide (v : Pair) (z : Path Z) (p : Poly) := z (taylor v.2 p + C v.1)

theorem slide_zero (z : Path Z) : slide Z 0 z = z := by
  funext p; simp [slide]

theorem slide_add (v w : Pair) (z : Path Z) :
    slide Z (v+w) z = slide Z v (slide Z w z) := by
  funext p
  simp only [slide,Prod.fst_add,Prod.snd_add,map_add,taylor_C,taylor_taylor,
    add_comm w.2 v.2,add_assoc]

theorem slide_meas (v : Pair) : Measurable (slide Z v) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

def track (n : ℤ) (y : Z.Y) (p : Poly) : Z.Y := Z.R (p.eval n) y

theorem track_meas (n : ℤ) : Measurable (track Z n) :=
  Measurable.of_eval (fun _ => (Z.mp _).measurable)

theorem track_shift (n : ℤ) (v : Pair) (y : Z.Y) :
    slide Z v (track Z n y) = track Z (n+v.2) (Z.R v.1 y) := by
  funext p
  simp only [track,slide,eval_add,taylor_eval,eval_C,Z.add]

def law : ProbabilityMeasure Z.Y := ⟨Z.μ,Z.prob⟩
def atTime (n : ℤ) : ProbabilityMeasure (Path Z) :=
  (law Z).map (track Z n)

end Joining

end Katznelson.Lifting.Averaging
end
