module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The rounding reduction for a repeated word (§3)

The rank d need not be even here. Only the integer matrix and the stated
left eigenrow are used; irreducibility and the other conjugates enter later.
The index of `correction D l u j` is the *starting* time j, so it denotes
the paper's e_{j+1}. Its scalar window is the inclusive interval [j,j+d].
-/

@[expose] public section
noncomputable section

open scoped Matrix
namespace PMix.Rounding

def error (z : ℝ) : ℝ := |z - round z|

theorem error_le_half (z : ℝ) : error z ≤ 1 / 2 := abs_sub_round z

theorem error_le (z : ℝ) (m : ℤ) : error z ≤ |z - m| := round_le z m

def powers (d : ℕ) (l : ℝ) : Fin d → ℝ := fun i => l ^ i.val

def exactRow (d : ℕ) (l u : ℝ) (j : ℕ) : Fin d → ℝ := fun i => u * l ^ (j + i.val)

def nearest (d : ℕ) (l u : ℝ) (j : ℕ) : Fin d → ℤ := fun i => round (exactRow d l u j i)

def residual (d : ℕ) (l u : ℝ) (j : ℕ) : Fin d → ℝ :=
  fun i => (nearest d l u j i : ℝ) - exactRow d l u j i

variable {d : ℕ}

def correction (D : Matrix (Fin d) (Fin d) ℤ) (l u : ℝ) (j : ℕ) : Fin d → ℤ :=
  nearest d l u (j+1) - nearest d l u j ᵥ* D

def Eigen (D : Matrix (Fin d) (Fin d) ℤ) (l : ℝ) : Prop :=
  powers d l ᵥ* D.map (Int.cast : ℤ → ℝ) = l • powers d l

def weight (D : Matrix (Fin d) (Fin d) ℤ) : ℝ :=
  1 + ∑ i, ∑ m, |(D m i : ℝ)|

def threshold (D : Matrix (Fin d) (Fin d) ℤ) : ℝ := (1 / 2 : ℝ) / weight D

theorem weight_pos (D : Matrix (Fin d) (Fin d) ℤ) : 0 < weight D :=
  add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem threshold_pos (D : Matrix (Fin d) (Fin d) ℤ) : 0 < threshold D :=
  div_pos (half_pos zero_lt_one) (weight_pos D)

variable {D : Matrix (Fin d) (Fin d) ℤ} {l : ℝ}

theorem abs_residual (l u : ℝ) (j : ℕ) (i : Fin d) :
    |residual d l u j i| = error (u * l ^ (j + i.val)) := by
  unfold residual nearest error exactRow
  rw [abs_sub_comm]

theorem exact_step (h : Eigen D l) (u : ℝ) (j : ℕ) :
    exactRow d l u j ᵥ* D.map (Int.cast : ℤ → ℝ) = exactRow d l u (j+1) := by
  funext i
  have he := congrFun h i
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, powers, Pi.smul_apply, smul_eq_mul] at he
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, exactRow]
  calc
    _ = u * l ^ j * (∑ m, l ^ m.val * (D m i : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [pow_add]
      ring
    _ = _ := by rw [he, pow_add l (j+1), pow_succ]; ring

theorem correction_eq (h : Eigen D l) (u : ℝ) (j : ℕ) (i : Fin d) :
    (correction D l u j i : ℝ) =
      residual d l u (j+1) i - ∑ m, residual d l u j m * (D m i : ℝ) := by
  have he := congrFun (exact_step h u j) i
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply] at he
  simp only [correction, Pi.sub_apply, Int.cast_sub, Matrix.vecMul, dotProduct, Int.cast_sum,
    Int.cast_mul, residual, sub_mul, Finset.sum_sub_distrib, he]
  ring

theorem correction_bound (h : Eigen D l) (u : ℝ) (j : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hwin : ∀ t, t ≤ d → error (u * l ^ (j + t)) ≤ η) (i : Fin d) :
    |(correction D l u j i : ℝ)| ≤ η * weight D := by
  have hr : |residual d l u (j+1) i| ≤ η := by
    rw [abs_residual, Nat.add_assoc]
    exact hwin _ (by omega)
  have hc : (∑ m, |(D m i : ℝ)|) ≤ ∑ p, ∑ m, |(D m p : ℝ)| :=
    Finset.single_le_sum (f := fun p => ∑ m, |(D m p : ℝ)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rw [correction_eq h, weight, mul_add, mul_one]
  refine (abs_sub _ _).trans (add_le_add hr ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hη)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [abs_mul, abs_residual]
  exact mul_le_mul_of_nonneg_right (hwin m.val m.isLt.le) (abs_nonneg _)

/-- The entire correction alphabet depends only on the matrix. -/
def alphabet (D : Matrix (Fin d) (Fin d) ℤ) : Set (Fin d → ℤ) :=
  {z | ∀ i, z i ∈ Set.Icc (-⌈(1 / 2 : ℝ) * weight D⌉) ⌈(1 / 2 : ℝ) * weight D⌉}

theorem finite_alphabet (D : Matrix (Fin d) (Fin d) ℤ) : (alphabet D).Finite :=
  Set.Finite.pi' fun _ => Set.finite_Icc _ _

theorem correction_mem (h : Eigen D l) (u : ℝ) (j : ℕ) :
    correction D l u j ∈ alphabet D := by
  intro i
  have hb := correction_bound h u j (half_pos (zero_lt_one : (0 : ℝ) < 1)).le
    (fun _ _ => error_le_half _) i
  have hh := abs_le.mp (hb.trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩

theorem finite_corrections (h : Eigen D l) :
    {z | ∃ (u : ℝ) (j : ℕ), correction D l u j = z}.Finite := by
  apply (finite_alphabet D).subset
  rintro _ ⟨u, j, rfl⟩
  exact correction_mem h u j

theorem correction_zero (h : Eigen D l) (u : ℝ) (j : ℕ)
    (hwin : ∀ t, t ≤ d → error (u * l ^ (j + t)) ≤ threshold D) :
    correction D l u j = 0 := by
  funext i
  have hb := correction_bound h u j (threshold_pos D).le hwin i
  rw [threshold, div_mul_cancel₀ _ (weight_pos D).ne'] at hb
  have hh := abs_lt.mp (hb.trans_lt (half_lt_self (zero_lt_one : (0 : ℝ) < 1)))
  have hi : (-1 : ℤ) < correction D l u j i := by exact_mod_cast hh.1
  have hj : correction D l u j i < (1 : ℤ) := by exact_mod_cast hh.2
  change correction D l u j i = 0
  omega

def badIndices (l u η : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => η < error (u * l ^ i)

def active (D : Matrix (Fin d) (Fin d) ℤ) (l u : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n-d)).filter fun j => correction D l u j ≠ 0

/-- A correction is charged to a pair (bad scalar index, offset within window).
Hence each scalar index can be charged at most d+1 times, including at the ends. -/
theorem active_card_le (h : Eigen D l) (u : ℝ) (n : ℕ) :
    (active D l u n).card ≤ (d+1) * (badIndices l u (threshold D) n).card := by
  let S := (Finset.range (d+1)).product (badIndices l u (threshold D) n)
  have hs : active D l u n ⊆ S.image (fun p => p.2 - p.1) := by
    intro j hj
    obtain ⟨hj', hj0⟩ := Finset.mem_filter.mp hj
    have hjn := Finset.mem_range.mp hj'
    have hex : ∃ t, t ≤ d ∧ threshold D < error (u * l ^ (j + t)) := by
      by_contra hn
      apply hj0
      exact correction_zero h u j fun t ht =>
        le_of_not_gt fun he => hn ⟨t, ht, he⟩
    obtain ⟨t, ht, he⟩ := hex
    refine Finset.mem_image.mpr ⟨(t,j+t), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.mpr (by dsimp; omega)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), he⟩
    · exact Nat.add_sub_cancel j t
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq ?_)
  simp [S]

theorem active_card_le_of_le (h : Eigen D l) {η : ℝ} (hη : η ≤ threshold D)
    (u : ℝ) (n : ℕ) :
    (active D l u n).card ≤ (d+1) * (badIndices l u η n).card := by
  refine (active_card_le h u n).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro j hj
  obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj, hη.trans_lt he⟩

theorem nearest_ne_zero (hd : 0 < d) {u : ℝ} {j : ℕ} (hg : 1 / 2 < |u * l^j|) :
    nearest d l u j ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, hd⟩
  change round (u * l^(j+0)) = 0 at h0
  have hm := abs_sub_round (u * l^j)
  rw [Nat.add_zero] at h0
  rw [h0, Int.cast_zero, sub_zero] at hm
  exact hg.not_ge hm

/-- The first coordinate alone separates the row from zero, uniformly as soon
as the scalar frequency is bounded in absolute value from below. -/
theorem uniform_nearest_ne_zero (hd : 0 < d) (hl : 1 < l) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ u : ℝ, a ≤ |u| → nearest d l u j ≠ 0 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((1 / 2 : ℝ) / a) hl
  refine ⟨N, fun j hj u hu => nearest_ne_zero hd ?_⟩
  have hp := pow_nonneg (zero_le_one.trans hl.le) j
  rw [abs_mul, abs_of_nonneg hp, mul_comm]
  have ht := hN.trans_le (pow_le_pow_right₀ hl.le hj)
  exact ((div_lt_iff₀ ha).mp ht).trans_le (mul_le_mul_of_nonneg_left hu hp)

end PMix.Rounding
