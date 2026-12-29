module
public import Covers.WeightsCont
public import Covers.Signals

/-! Continuity of both outputs, using only the valid state space for rescaling. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

variable {S : Set Profile} (t : ℕ) (p : S)

theorem Y_cont (v : Site) : Continuous (fun u : Settings × Ribbon S => Y t u.1 u.2 v) :=
  alter_cont (X:=Settings × Ribbon S) (z:=fun u => u.2.lane v) (w:=fun u => (conditional t u.1 u.2).mass (test v))
    ((Ribbon.lane_cont v).comp continuous_snd) ((Law.eval _).comp (conditional_cont t))
    (fun u => ((conditional t u.1 u.2).bound _).1) (fun u => bounded t v u.1 u.2)

theorem V_cont (v : Site) : Continuous (fun u : Settings × Ribbon S => V t p u.1 u.2 v) :=
  (merge_cont (common t)).comp
    (f := fun u : Settings × Ribbon S =>
      (reset p v u.1,Iris.cross (before t) (Y t u.1 u.2 v) (pole t p v u.1)))
    (((reset_cont p v).comp continuous_fst).prodMk
      ((cross_cont (before t)).comp
        (f:=fun u : Settings × Ribbon S => (Y t u.1 u.2 v,pole t p v u.1))
        ((Y_cont t v).prodMk ((pole_cont t p v).comp continuous_fst))))

theorem bank_cont : Continuous (uncurry (bank t p)) :=
  ((profile_cont t p).prodMk (continuous_pi fun v =>
    (pad_cont (order t)).comp ((pad_cont (lowerAt t)).comp (V_cont t p v)))).subtype_mk _

theorem joint_cont : Continuous (uncurry (joint t p)) :=
  (merge_cont (lowerAt t)).comp
    (f:=fun u : Settings × Ribbon S =>
      (V t p u.1 u.2 (t,false),(rot u.1.1).val * V t p u.1 u.2 (t,true)))
    ((V_cont t p _).prodMk (((rot_cont.comp continuous_fst.fst).subtype_val).mul (V_cont t p _)))

theorem out_cont : Continuous (fun u : (Settings × Ribbon S) × Spin =>
    out t p u.1.1 u.1.2 u.2) :=
  ((cross_cont (order t)).comp
    (f:=fun u : (Settings × Ribbon S) × Spin =>
      (joint t p u.1.1 u.1.2,pad (lowerAt t) (pad (common t) (pad (before t) u.2.val))))
    (((joint_cont t p).comp continuous_fst).prodMk
      ((pad_cont (lowerAt t)).comp ((pad_cont (common t)).comp
        ((pad_cont (before t)).comp continuous_snd.subtype_val))))).subtype_mk _

end Katznelson.Answer
end
