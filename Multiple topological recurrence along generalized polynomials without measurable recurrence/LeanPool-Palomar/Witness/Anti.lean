module
public import Witness.Moments
public import Witness.Cells
public import Katznelson.Central
/-! Anti-concentration for the majority threshold, using the elementary
middle-binomial estimate in the Katznelson library. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset
variable {I : Type} [Fintype I]

def zeros (x : I → Bit) := univ.filter (fun i => x i = 0)

theorem zeros_injective : Function.Injective (zeros (I := I)) := by
  intro x y e
  funext i
  have h : x i = 0 ↔ y i = 0 := by
    rw [← show i ∈ zeros x ↔ x i = 0 by simp [zeros], e]
    simp [zeros]
  rcases bit_cases (x i) with hx|hx
  · exact hx.trans (h.mp hx).symm
  · rcases bit_cases (y i) with hy|hy
    · exact (h.mpr hy).trans hy.symm
    · exact hx.trans hy.symm

theorem total_sign (x : I → Bit) :
    score univ x = 2 * ((zeros x).card : ℝ) - Fintype.card I := by
  have h (i : I) : sign (x i) = 2 * (if x i = 0 then (1 : ℝ) else 0) - 1 := by
    by_cases hi : x i = 0 <;> norm_num [sign,hi]
  simp only [score,h,sum_sub_distrib,← mul_sum,sum_boole,zeros,sum_const,nsmul_eq_mul,
    mul_one,card_univ]

theorem short_card {s : Finset ℕ} {N R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i ∈ s, |2*(i : ℝ) - N| ≤ R) : (s.card : ℝ) ≤ R+1 := by
  rcases eq_empty_or_nonempty s with rfl | hn
  · simp; linarith
  let a := s.min' hn
  let b := s.max' hn
  have ha : a ∈ s := min'_mem s hn
  have hb : b ∈ s := max'_mem s hn
  have hab : a ≤ b := min'_le _ _ hb
  have cnt : s.card ≤ b-a+1 := by
    rw [← card_range (b-a+1)]
    refine card_le_card_of_injOn (fun i => i-a) ?_ ?_
    · intro i hi
      have hi' : i ≤ b := le_max' _ _ hi
      exact mem_range.mpr (show i-a < b-a+1 by omega)
    · intro i hi j hj he
      have hi' : a ≤ i := min'_le _ _ hi
      have hj' : a ≤ j := min'_le _ _ hj
      change i-a = j-a at he
      omega
  have le : (s.card : ℝ) ≤ ↑(b-a+1) := by exact_mod_cast cnt
  rw [Nat.cast_add_one, Nat.cast_sub hab] at le
  linarith [(abs_le.mp (h a ha)).1,(abs_le.mp (h b hb)).2]

theorem middle_root (h : ℕ) :
    root h * ((width h).choose (width h / 2) : ℝ) ≤ 2 * mass (Cell h) := by
  let n := width h
  let c : ℝ := (n.choose (n / 2) : ℝ)
  have hmass : mass (Cell h) = (2:ℝ)^n := by
    simp [mass,Cell,Bit,ZMod.card,n]
  have hb : (↑(n/2+1) : ℝ)*c^2 ≤ ((2:ℝ)^n)^2 := by
    unfold c
    exact_mod_cast Katznelson.FiniteRotation.middle n
  have hn : (n : ℝ) ≤ 4 * ↑(n/2+1) := by exact_mod_cast (show n ≤ 4*(n/2+1) by omega)
  rw [hmass]
  apply (sq_le_sq₀ (mul_nonneg (root_pos _).le (by positivity)) (by positivity)).mp
  rw [mul_pow,root_sq,mul_pow (2:ℝ)]
  change (n:ℝ) * c^2 ≤ 2^2 * _
  linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg c)]

end Witness
