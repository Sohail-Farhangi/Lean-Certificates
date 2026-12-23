module
public import Witness.Cells
public import Witness.Moments
/-! Simultaneous fourth-moment control at all nodes of the tree. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset

def tailEvent {I : Type} [DecidableEq I] [Fintype I] (S : Finset I) (R : ℝ) :=
  univ.filter (fun x : I → Bit => R < |score S x|)

theorem markov4 {I : Type} [DecidableEq I] [Fintype I] (S : Finset I) {R : ℝ}
    (hR : 0 < R) :
    ((tailEvent S R).card : ℝ) * R^4 ≤ 3*(S.card : ℝ)^2 * mass I := by
  calc
    _ = ∑ _x ∈ tailEvent S R, R^4 := by simp
    _ ≤ ∑ x ∈ tailEvent S R, score S x ^ 4 := by
      apply sum_le_sum
      intro x hx
      have h := pow_le_pow_left₀ hR.le (mem_filter.mp hx).2.le 4
      rwa [← abs_pow,abs_of_nonneg (show 0 ≤ score S x ^ 4 by positivity)] at h
    _ ≤ ∑ x : I → Bit, score S x ^ 4 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [fourth]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by unfold mass; positivity)

def badLevel (h d : ℕ) (H : ℝ) : Finset (Word h) :=
  univ.biUnion fun i : Cell d => tailEvent (fibre h i) (H * root h * price d)

theorem level_identity {h d : ℕ} (hd : d ≤ h) (M : ℝ) :
    (width d : ℝ) * (3 * (width (h-d) : ℝ)^2 * M) =
      3 * (1/4 : ℝ)^d * M * (root h ^ 4 * price d ^ 4) := by
  have e : root h ^ 4 = ((width d : ℝ) * width (h-d))^2 := by
    rw [show 4 = 2*2 from rfl,pow_mul,root_sq,← Nat.cast_mul, ← width_add,
      Nat.add_sub_of_le hd]
  rw [e]
  conv_lhs => rw [← mul_one ((width d : ℝ) * (3 * (width (h-d) : ℝ)^2 * M)), ← level_ratio d]
  ring

theorem level_count {h d : ℕ} (hd : d ≤ h) {H : ℝ} (hh : 0 < H) :
    ((badLevel h d H).card : ℝ) * H^4 ≤ 3*(1/4 : ℝ)^d * mass (Cell h) := by
  let R := H * root h * price d
  have hr : 0 < R := mul_pos (mul_pos hh (root_pos _)) (price_pos _)
  have hs : 0 < root h ^ 4 * price d ^ 4 := by
    have := root_pos h
    have := price_pos d
    positivity
  apply le_of_mul_le_mul_right _ hs
  rw [← level_identity hd]
  have hcnt : (badLevel h d H).card ≤ ∑ i : Cell d, (tailEvent (fibre h i) R).card :=
    card_biUnion_le
  calc
    _ = ((badLevel h d H).card : ℝ) * R^4 := by unfold R; ring
    _ ≤ (↑(∑ i : Cell d, (tailEvent (fibre h i) R).card) : ℝ) * R^4 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
    _ = ∑ i : Cell d, ((tailEvent (fibre h i) R).card : ℝ) * R^4 := by
      rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ _ : Cell d, (3 * (width (h-d) : ℝ)^2 * mass (Cell h)) := by
      apply sum_le_sum
      intro i _
      refine (markov4 (fibre h i) hr).trans ?_
      have e : ((fibre h i).card : ℝ) ≤ width (h-d) := by exact_mod_cast fibre_size i hd
      unfold mass
      gcongr
    _ = _ := by simp [Cell]
end Witness
