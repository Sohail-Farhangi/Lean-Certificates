module
public import Revision.AJPlane

/-! The polynomial reindexing really implements a parameter shift; the constant coordinate represents fixed functions. -/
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
namespace Law
variable {Z : Process} (J : Law Z)
theorem move_read (w : Word Z) (i : ℤ) (z : Path Z) :
    read (Word.move 0 i w) z = read w (slide Z (b i) z) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨p,f⟩ := l
    change read ((taylor i p - 0,f)::Word.move 0 i w) z = _
    rw [read,read,ih]
    simp only [slide,b,sub_zero,map_zero,add_zero]

theorem moved (w : Word Z) (i : ℤ) :
    (J.cyl (Word.move 0 i w)).vec = J.U (b i) (J.cyl w).vec := by
  apply Lp.ext
  refine (J.cyl_ae _).trans (EventuallyEq.trans ?_ (J.U_ae _ _).symm)
  filter_upwards [(J.seq.mp i).quasiMeasurePreserving.ae (J.cyl_ae w)] with z hz
  exact (move_read w i z).trans hz.symm

theorem fixed (a : Signal Z) : (J.cyl [(0,a)]).vec = J.copy 0 a.vec := by
  apply Lp.ext
  refine (J.cyl_ae _).trans (EventuallyEq.trans ?_ (J.copy_ae _ _).symm)
  filter_upwards [(J.coord 0).quasiMeasurePreserving.ae a.ae] with z hz
  change a (z 0) * 1 = a.vec (z 0)
  exact (mul_one _).trans hz.symm

theorem fixed_eval (a : Signal Z) (n : ℤ) : Word.x [(0,a)] n = a.vec := by
  unfold Word.x; congr 1
  apply Signal.ext; intro y
  rw [Word.raw_cons]
  change a (Z.R ((0:Poly).eval n) y) * 1 = a y
  rw [eval_zero,Z.zero,mul_one]
end Law
end Joining

end Katznelson.Lifting.Averaging
end
