module
public import Revision.AJExceptional

/-! Expansion of a marked input in a cylinder and reordering of its retained part. -/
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
theorem cycle (p : Poly) (a : Signal Z) (w v : Word Z) :
    (J.cyl ((p,a)::(w ++ v))).vec = (J.cyl (w ++ (p,a)::v)).vec := by
  apply Lp.ext
  refine (J.cyl_ae _).trans (EventuallyEq.trans ?_ (J.cyl_ae _).symm)
  filter_upwards with z
  erw [read,read_append,read_append,read,mul_left_comm]

theorem expand (p : Poly) {a c d : Signal Z} (he : ∀ y, a y = c y + d y) (w : Word Z) :
    (J.cyl ((p,a)::w)).vec = (J.cyl ((p,c)::w)).vec + (J.cyl ((p,d)::w)).vec := by
  apply Lp.ext
  refine (J.cyl_ae _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [J.cyl_ae ((p,c)::w),J.cyl_ae ((p,d)::w)] with z hc hd
  rw [Pi.add_apply,hc,hd]
  change read ((p,a)::w) z = read ((p,c)::w) z + read ((p,d)::w) z
  erw [read,read,read,he,add_mul]
end Law
end Joining

end Katznelson.Lifting.Averaging
end
