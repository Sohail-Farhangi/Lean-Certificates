module
public import Katznelson.Corners

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n p : ℕ} [NeZero p] {δ : ℝ} {x y : Fin n → ℝ} (i : Fin n)

theorem overlap_weight (hd : 0 ≤ δ)
    (h : ∀ j, Aligned p (x j) (y j) δ) :
    1 - n*δ ≤ ∑ a : Corner n p, min (weight i x a) (weight i y a) := by
  let f (j : Fin n) (a : ZMod p) := min (factor i x j a) (factor i y j a)
  have hp (j a) : 0 ≤ f j a := le_min (factor_pos ..) (factor_pos ..)
  have hh (j) : 1-δ ≤ ∑ a, f j a := by
    unfold f factor
    by_cases hj : j ≤ i
    · simpa only [ite_eq_left hj] using (h j).overlap
    simp [hj,hd]
  have he (s : Finset (Fin n)) : 1 - s.card*δ ≤ ∏ j ∈ s, ∑ a, f j a := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      rw [card_insert_of_notMem hb,prod_insert hb,Nat.cast_add,Nat.cast_one]
      have hl := mul_le_mul_of_nonneg_left ih
        (show 0 ≤ ∑ a, f b a from sum_nonneg fun a _ => hp b a)
      have hu : ∑ a, f b a ≤ 1 := by
        apply (sum_le_sum (s := univ) (fun a _ =>
          min_le_left (factor i x b a) (factor i y b a))).trans
        by_cases h : b ≤ i <;> simp [factor,h,hat_mass]
      nlinarith [hh b,mul_nonneg (show 0 ≤ (s.card:ℝ)*δ by positivity) (sub_nonneg.mpr hu)]
  have htot := he univ
  rw [card_univ,Fintype.card_fin,Fintype.prod_sum f] at htot
  refine htot.trans (sum_le_sum fun a _ => le_min ?_ ?_)
  · exact prod_mono (fun j _ => hp j (a j)) (fun _ _ => min_le_left _ _)
  exact prod_mono (fun j _ => hp j (a j)) (fun _ _ => min_le_right _ _)

theorem weight_l1 (hd : 0 ≤ δ) (h : ∀ j, Aligned p (x j) (y j) δ) :
    ∑ a : Corner n p, |weight i x a - weight i y a| ≤ 2*n*δ := by
  have hm (u v : ℝ) : |u-v| = u+v-2*min u v := by
    rcases le_total u v with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp only [hm,sum_sub_distrib,sum_add_distrib,← mul_sum,mass]
  linarith [overlap_weight i hd h]

end Katznelson.FiniteRotation.Table
end
