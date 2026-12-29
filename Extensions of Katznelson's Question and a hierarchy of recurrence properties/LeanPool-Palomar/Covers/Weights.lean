module
public import Covers.Ribbon
public import Covers.Alter

/-! Answer recursion: moment identities for the reset, pole and reweighted incoming amplitude. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

def four : Iris.Order := ⟨4,by decide⟩
def order : ℕ → Iris.Order
  | 0 => four
  | t+1 => up (up (up (up (order t))))

abbrev lowerAt (t : ℕ) := up (order t)
abbrev common (t : ℕ) := up (lowerAt t)
abbrev before (t : ℕ) := up (common t)
abbrev incoming (t : ℕ) := up (before t)

theorem order_succ (t : ℕ) : order (t+1) = incoming t := by rw [order]

def question (t : ℕ) := bit (ask t) true

abbrev Settings := Torus × Bud × Coin

variable {S : Set Profile} (t : ℕ) (p : S)

def conditional (s : Settings) (x : Ribbon S) :=
  x.prob.biased (question t) s.2.2

def profile (s : Settings) (x : Ribbon S) := blend p s.2.1 (conditional t s x)

def reset (v : Site) (s : Settings) : ℍ :=
  if p.val (ask v.1) = v.2 then s.2.1.tail • (1:ℍ) else 0

def pole (v : Site) (s : Settings) : ℍ :=
  if role t = v.1 ∧ p.val (ask v.1) ≠ v.2 then s.2.1.head else ‖s.2.1.head‖ • (1:ℍ)

theorem reset_len (v : Site) (s : Settings) :
    ‖reset p v s‖^2 = s.2.1.tail^2 * (Law.point p).mass (test v) := by
  change _ = _ * hit p.val (test v)
  unfold reset
  split
  · rename_i h
    rw [hit_yes (C:=test v) (p:=p.val) h,sq_smul,norm_one,one_pow]
  rename_i h
  rw [hit_no (C:=test v) (p:=p.val) h]
  simp

theorem pole_len (v : Site) (s : Settings) :
    ‖pole t p v s‖^2 = ‖s.2.1.head‖^2 := by
  unfold pole
  split
  · rfl
  rw [sq_smul,norm_one,one_pow,mul_one]

theorem bounded (v : Site) (s : Settings) (x : Ribbon S) :
    (conditional t s x).mass (test v) ≤ 2 * ‖x.lane v‖^2 := by
  rw [x.rule]
  exact (x.prob.tilt_bounds (question t) s.2.2.property _).2

end Katznelson.Answer
end
