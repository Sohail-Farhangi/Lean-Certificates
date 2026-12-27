module
public import Katznelson.Characters

/-! Orthogonality and a large value on each central orbit (Lemmas 11.1 and 17.1). -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open scoped ComplexConjugate

variable {G : Type} [Group G] {M d : ℕ} {c : G} {k : ℤ} {F : Fin d → G → ℂ}

def Wave (M : ℕ) (c : G) (k : ℤ) (F : Fin d → G → ℂ) : Prop :=
  ∀ i x, F i (c*x) = ch (k+i.val) (root M) * F i x

theorem periodic_sum {A : Type} [AddCommGroup A] {f : G → A}
    (hc : c^M = 1) (x : G) :
    ∑ t ∈ range M, f (c*(c^t*x)) = ∑ t ∈ range M, f (c^t*x) := by
  have e := (sum_range_succ' (fun n => f (c^n*x)) M).symm.trans
    (sum_range_succ (fun n => f (c^n*x)) M)
  simp only [hc,pow_zero,one_mul,pow_succ' c, mul_assoc] at e
  exact add_right_cancel e

theorem cross (hf : Wave M c k F) (hc : c^M = 1) (hd : d ≤ M) (x : G)
    (i j : Fin d) (hne : i ≠ j) :
    ∑ t ∈ range M, F i (c^t*x) * conj (F j (c^t*x)) = 0 := by
  have e := periodic_sum (f := fun z => F i z * conj (F j z)) hc x
  let a : ℤ := (i.val:ℤ) - j.val
  have ha : ch a (root M) ≠ 1 := by
    rw [show ch a (root M) = ch 1 (a • root M) by simp [ch]]
    exact ch_one_ne (root_nonzero (by unfold a; omega) (by unfold a; omega))
  have eq (z : G) : F i (c*z) * conj (F j (c*z)) =
      ch a (root M) * (F i z * conj (F j z)) := by
    rw [hf,hf,map_mul,← ch_neg,show a = k + i.val + -(k+j.val) by unfold a; omega,ch_add (k + i.val) (-(k+j.val))]
    ring
  simp_rw [eq,← mul_sum] at e
  exact (mul_eq_zero.mp (show (ch a (root M) - 1) *
    (∑ t ∈ range M, F i (c^t*x) * conj (F j (c^t*x))) = 0 by
      rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr ha)

def power (F : Fin d → G → ℂ) (x : G) := ∑ i, ‖F i x‖ ^ 2

theorem Wave.power_eq (hf : Wave M c k F) (x : G) : power F (c*x) = power F x := by
  unfold Wave at hf
  simp only [power,hf,norm_mul,ch_norm,one_mul]

theorem Wave.parseval (hf : Wave M c k F) (hc : c^M = 1) (hd : d ≤ M) (x : G) :
    ∑ t ∈ range M, ‖∑ i, F i (c^t*x)‖ ^ 2 =
    ∑ t ∈ range M, power F (c^t*x) := by
  apply Complex.ofReal_injective
  simp only [power,Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm, sum_comm (s := range M) (t := univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_eq_single_of_mem i (mem_univ _) fun j _ h => cross hf hc hd x j i h

theorem Wave.peak (hf : Wave M c k F) (hc : c^M = 1) (hd : d ≤ M) (hp : 0 < M) (x : G) :
    ∃ n < M, power F (c^n*x) ≤ ‖∑ i, F i (c^n*x)‖ ^ 2 := by
  by_contra! h
  exact (hf.parseval hc hd x).not_lt (sum_lt_sum_of_nonempty
    (nonempty_range_iff.mpr hp.ne') fun t ht => h t (mem_range.mp ht))

end Katznelson.CentralShift
end
