module
public import Covers.Socket

/-! A later stream is injected exactly one rank below the earlier endpoint. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion

def splice (t : ℕ) (x y : Spin) : Spin :=
  Iris.unit (Iris.cross (tip t) x.val y.val) (by rw [cross_sq,Spin.norm,Spin.norm]; norm_num)

theorem splice_cont (t : ℕ) : Continuous (uncurry (splice t)) :=
  ((cross_cont (tip t)).comp
    (f:=fun x : Spin × Spin => (x.1.val,x.2.val))
    (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val)).subtype_mk _

theorem splice_left (t : ℕ) (x y : Spin) :
    splice t (gear (t+1)*x) y = twist (tip t).val 1 * splice t x y := by
  apply Subtype.ext
  rw [gear,degree_succ]
  have hh := cross_turn (tip t) 1 0 x.val y.val
  rw [zero_R,add_zero] at hh
  exact hh

theorem splice_right (t : ℕ) (x y : Spin) :
    splice t x (gear (t+1)*y) = twist (tip t).val 1 * splice t x y := by
  apply Subtype.ext
  rw [gear,degree_succ]
  have hh := cross_turn (tip t) 0 1 x.val y.val
  rw [zero_R,zero_add] at hh
  exact hh

theorem roll_cont (t : ℕ) : Continuous (roll t) := lower_cont _
theorem drop_cont (t : ℕ) : Continuous (drop t) := (lower_cont _).comp (roll_cont t)

def rest (t : ℕ) (x : Panel) (b : Bool) (v : Socket) :=
  if b then roll t (x (channel true v)) else
    splice t (x (channel false v)) (x (bus (port v (t+1))))

theorem rest_cont (t : ℕ) (b : Bool) (v : Socket) :
    Continuous (fun x => rest t x b v) := by
  cases b
  · exact (splice_cont t).comp (f := fun x : Panel =>
      (x (channel false v),x (bus (port v (t+1)))))
      ((continuous_apply _).prodMk (continuous_apply _))
  exact (roll_cont t).comp (continuous_apply (channel true v))

end Katznelson.Watch
end
