module
public import Witness.Mask
/-! A one-level mask certificate and the graph with labeled vertices. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset Filter

theorem leaf_ok {d : ℕ} (a : Word d) :
    gauge.ok (leaf a) (((univ.filter fun i => a i ≠ 0).card : ℝ) * price d) := by
  let b : Path := fun j i => if j = d then a (cell d i.val) else 0
  refine eventually_atTop.mpr ⟨d,?_⟩
  intro h hh
  have hd : d ∈ range (h+1) := mem_range.mpr (by omega)
  refine ⟨b,?_,?_⟩
  · intro i
    unfold traceAt
    rw [sum_eq_single_of_mem d hd]
    · simp [b,leaf]
    · intro j _ he
      simp [b,he]
  · unfold cost
    rw [sum_eq_single_of_mem d hd]
    · rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      apply le_of_eq
      apply sum_congr rfl
      intro i _
      by_cases hi : a i = 0 <;> simp [b,charge,hi]
    · intro j _ hj
      simp [b,hj,charge]

def snip (v : Mask) {d : ℕ} (a : Word d) : Mask :=
  leaf (fun i : Cell d => a i * v.val i.val)

theorem snip_ok {v : Mask} {d K : ℕ} {x y : Word d}
    (hv : AtLevel v.val d) (hxy : Katznelson.Hamming.arc 1 K x y) :
    gauge.ok (snip v y - snip v x - v) (↑K * price d) := by
  let a : Word d := fun i => (y i - x i - 1) * v.val i.val
  have e : snip v y - snip v x - v = leaf a := by
    apply Subtype.ext
    funext i
    change y (cell d i) * v.val (cell d i).val - x (cell d i) * v.val (cell d i).val -
      v.val i = (y (cell d i) - x (cell d i) - 1) * v.val (cell d i).val
    rw [hv]
    ring
  rw [e]
  apply gauge.mono (leaf_ok a)
  apply mul_le_mul_of_nonneg_right _ (price_pos _).le
  have le : (univ.filter fun i => a i ≠ 0).card ≤ K := by
    refine le_trans (card_le_card ?_) hxy
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hi).2
      (by simp [a,e])⟩
  exact_mod_cast le

theorem mask_sub_comm (x y : Mask) : x - y = y - x := by
  apply Subtype.ext
  funext i
  change x.val i - y.val i = y.val i - x.val i
  simp [sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm]
end Witness
