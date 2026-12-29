module
public import Covers.Stage

/-! Continuity of the state-space recursion at all the ranks. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion

variable {S : Set Profile}

theorem charge_cont : Continuous (uncurry (charge (S:=S))) :=
  ((Ribbon.prob_cont.comp continuous_snd).prodMk (continuous_pi fun v =>
    ((Ribbon.lane_cont v).comp continuous_snd).mul
      ((continuous_apply (Sum.inl (some v) : Slot)).comp continuous_fst).subtype_val)).subtype_mk _

theorem paint_cont : Continuous (uncurry (paint (S:=S))) :=
  ((charge_cont.comp (f:=fun u : Locks × State S => (u.1,u.2.1.1))
    (continuous_fst.prodMk continuous_snd.fst.fst)).prodMk
    (continuous_snd.fst.snd.mul ((continuous_apply (.inl none : Slot)).comp
      continuous_fst))).prodMk
    (continuous_pi fun v => ((continuous_apply v).comp continuous_snd.snd).mul
      ((continuous_apply (.inr v : Slot)).comp continuous_fst))

theorem start_cont (t : ℕ) (p : S) : Continuous (uncurry (start t p)) :=
  (((bank_cont t p).comp (f:=fun u : Raw × State S => (u.1.1,u.2.1.1))
    (continuous_fst.fst.prodMk continuous_snd.fst.fst)).prodMk
    ((out_cont t p).comp (f:=fun u : Raw × State S => ((u.1.1,u.2.1.1),u.2.1.2))
      ((continuous_fst.fst.prodMk continuous_snd.fst.fst).prodMk continuous_snd.fst.snd))).prodMk
    ((Watch.step_cont t).comp (f:=fun u : Raw × State S => (u.1.2,u.2.2))
      (continuous_fst.snd.prodMk continuous_snd.snd))

theorem stage_cont (t : ℕ) (p : S) : Continuous (uncurry (stage t p)) :=
  paint_cont.comp (f:=fun u : Input × State S => (u.1.2,start t p u.1.1 u.2))
    (continuous_fst.snd.prodMk ((start_cont t p).comp
      (f:=fun u : Input × State S => (u.1.1,u.2)) (continuous_fst.fst.prodMk continuous_snd)))

end Katznelson.Stages
end
