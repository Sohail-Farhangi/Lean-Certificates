module
public import Covers.Signals

/-! Pure rotations of an ideal input preserve the update law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

def change (t : ℕ) (lo hi : ℤ) (s : Settings) : Settings :=
  (lo • root (common t).val + s.1,s.2.1.act (order (t+1)) hi,s.2.2)

@[simp] theorem unchanged (t : ℕ) (s : Settings) : change t 0 0 s = s := by
  simp only [change,zero_smul,zero_add]
  exact Prod.ext rfl (Prod.ext (Subtype.ext (Prod.ext (zero_R _ _) rfl)) rfl)

variable {S : Set Profile} {t : ℕ} {p : S} {x y : Ribbon S} {s : Settings}

def spark (t : ℕ) (p : S) (v : Site) (hi : ℤ) : ℤ :=
  if role t = v.1 ∧ p.val (ask v.1) ≠ v.2 then hi else 0

theorem pole_change (t : ℕ) (p : S) (v : Site) (s : Settings) (lo hi : ℤ) :
    pole t p v (change t lo hi s) = R (incoming t) (spark t p v hi) (pole t p v s) := by
  have he : ‖(s.2.1.act (order (t+1)) hi).head‖ = ‖s.2.1.head‖ := by
    rw [Bud.act_head,R,norm_mul,Spin.norm,one_mul]
  unfold pole spark
  split
  · rw [change,order_succ]; rfl
  rw [zero_R]
  exact congrArg (· • (1:ℍ)) he

theorem same_profile (t : ℕ) (p : S) (s : Settings) (lo hi : ℤ) (h : y.prob = x.prob) :
    profile t p (change t lo hi s) y = profile t p s x := by
  simp only [profile,conditional,change,h,blend_act]

theorem Y_change (t : ℕ) (s : Settings) (lo hi a : ℤ) (v : Site)
    (hp : y.prob = x.prob) (hd : y.lane v = R (order (t+1)) a (x.lane v)) :
    Y t (change t lo hi s) y v = R (incoming t) a (Y t s x v) := by
  simp only [Y,conditional,change,hp,hd,order_succ,alter_turn]

end Katznelson.Answer
end
