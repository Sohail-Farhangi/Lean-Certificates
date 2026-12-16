module
public import Katznelson.Cyclic

@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ} [NeZero p]

def stepWt (a t : ZMod p) : ZMod p :=
  if (a+t).val < a.val then -1 else 0

theorem step_diff (a t : ZMod p) :
    stepWt a (t+1) - stepWt (a+1) t =
      (if t+1 = 0 then 1 else 0) - (if a.val+1 = p then 1 else 0) := by
  have ha := a.val_lt
  have h := (a+(t+1)).val_lt
  have he : (a+(t+1)).val = a.val ↔ t+1 = 0 :=
    (ZMod.val_injective p).eq_iff.trans add_eq_left
  have hv : (a+1).val = (a.val+1)%p := by
    rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  unfold stepWt
  rw [show a+1+t = a+(t+1) by abel,hv]
  simp only [← he]
  by_cases e : a.val+1 = p
  · rw [e,Nat.mod_self]
    split_ifs <;> first | omega | simp
  rw [Nat.mod_eq_of_lt (by omega : a.val+1 < p)]
  split_ifs <;> first | omega | simp

namespace Cyclic
variable (A : Cyclic X p)
def act (w : ZMod p → ZMod p) (f : Co X p) : Co X p :=
  ∑ t, fun l => w t * pull (A.S t) f l

theorem act_eval (w : ZMod p → ZMod p) (f : Co X p) (l : List X) :
    A.act w f l = ∑ t, w t * f (A.sh t l) := by
  simp only [act,Finset.sum_apply,pull,sh]

theorem bd_act (w : ZMod p → ZMod p) (f : Co X p) :
    bd (A.act w f) = A.act w (bd f) := by
  simp only [act,bd_sum,bd_mul,bd_pull]


theorem step_act (a : ZMod p) (f : Co X p) (l : List X) (h : A.N f l = 0) :
    A.act (stepWt a) f l - A.act (stepWt (a+1)) f (A.sh 1 l) = f l := by
  rw [act_eval,act_eval,← Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
    (fun t => stepWt a t * f (A.sh t l)), ← sum_sub_distrib]
  calc
    _ = ∑ t : ZMod p, ((if t = 0 then 1 else 0) -
        (if a.val+1 = p then (1 : ZMod p) else 0)) * f (A.sh t l) := by
      refine Eq.trans (b := ∑ t, ((if t+1 = 0 then 1 else 0) -
        (if a.val+1 = p then (1 : ZMod p) else 0)) * f (A.sh (t+1) l)) ?_ ?_
      · apply sum_congr rfl
        intro t _
        change stepWt a (t+1) * f (A.sh (t+1) l) - _ = _
        rw [← sh_add,add_comm (1 : ZMod p) t,← sub_mul,step_diff]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
        (fun t => ((if t = 0 then 1 else 0) - (if a.val+1 = p then 1 else 0)) *
          f (A.sh t l))
    _ = _ := by
      rw [N_eval] at h
      simp only [sub_mul, sum_sub_distrib, ← mul_sum,h,mul_zero,sub_zero]
      simp [ite_mul]


theorem stable {l : List X} {f : Co X p} (h : ∀ t, A.D f (A.sh t l) = 0)
    (t : ZMod p) : f (A.sh t l) = f l := by
  suffices ∀ n : ℕ, f (A.sh n l) = f l by simpa using this t.val
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e := h n
    rw [D_eval,← sh_add,sub_eq_zero] at e
    rw [Nat.cast_succ,← e,ih]

def wt (i : ℕ) (a t : ZMod p) : ZMod p :=
  if i%2 = 0 then (if a = 0 ∧ t = 0 then 1 else 0) else stepWt a t

def solve (b : List X → ZMod p) (i : ℕ) (f : Co X p) : Co X p :=
  fun l => A.act (wt i (b l)) f l

theorem solve_even {b : List X → ZMod p} {l : List X} {i : ℕ} (e : i%2 = 0)
    (hb : ∀ t, b (A.sh t l) = b l + t) (f : Co X p)
    (h : ∀ t, A.D f (A.sh t l) = 0) :
    A.op i (A.solve b i f) l = f l := by
  rw [op,ite_eq_left e,N_eval]
  have aux (t : ZMod p) : A.solve b i f (A.sh t l) =
      if t = -(b l) then f l else 0 := by
    by_cases z : b l + t = 0
    · have hu : t = -(b l) := eq_neg_of_add_eq_zero_right z
      simp [solve,act_eval,wt,e,hb,hu,ite_mul,A.stable h]
    · have hu : t ≠ -(b l) := fun he => z (by rw [he,add_neg_cancel])
      simp [solve,act_eval,wt,e,hb,z,hu]
  simp [aux]


theorem solve_next {b : List X → ZMod p} {l : List X} (i : ℕ)
    (hb : ∀ t, b (A.sh t l) = b l + t) (f : Co X p)
    (h : ∀ t, A.op i f (A.sh t l) = 0) :
    A.op (i+1) (A.solve b (i+1) f) l = f l := by
  by_cases e : i%2 = 0
  · have hn : A.N f l = 0 := by simpa only [op,e,ite_true,sh_zero] using h 0
    have ne : (i+1)%2 ≠ 0 := by omega
    have hw : wt (i+1) = stepWt (p:=p) := by funext a t; simp [wt,ne]
    simp only [op,ne,ite_false,D_eval,solve,hw,hb]
    exact A.step_act _ f l hn
  apply A.solve_even (by omega) hb
  simpa only [op,e,ite_false] using h

theorem act_zero (w : ZMod p → ZMod p) (f : Co X p) (l : List X)
    (h : ∀ t, f (A.sh t l) = 0) : A.act w f l = 0 := by
  simp [act_eval,h]

end Cyclic

end Katznelson.Hamming
end
