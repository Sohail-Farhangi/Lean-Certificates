module

public import Sharp.Spectrum
public import Sharp.Middle

/-! # All degrees, including the parity obstruction -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

variable {n d k : ℕ}

theorem lam_middle (hd : 0 < d) (hdn : d < n) (hk : k ≤ n) :
    |lam n d k| ≤ ((n:ℝ)+1) * qRate n d ^ min k (n-k) := by
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h]
    exact lam_half hd hdn (by omega)
  · rw [min_eq_right h]
    have b := lam_half hd hdn (k := n-k) (by omega)
    simpa only [lam_flip _ hk, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using b

/-- Lemma A.3. -/
theorem spectral_estimates (hd : 0 < d) (hdn : d < n) (hk : k ≤ n) :
    |lam n d k - (rho n d)^k| ≤ (k:ℝ)*(k-1:ℕ)/n ∧
    lam n d (n-k) = (-1)^d * lam n d k ∧
    |lam n d k| ≤ ((n:ℝ)+1) * qRate n d ^ min k (n-k) := by
  exact ⟨lam_low (hd.trans hdn) hdn.le (abs_lam_le hdn.le) k hk, lam_flip d hk,
    lam_middle hd hdn hk⟩

theorem pow_diff {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (k : ℕ) :
    |x^k-y^k| ≤ (k:ℝ)*|x-y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x^(k+1)-y^(k+1) = x*(x^k-y^k) + y^k*(x-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    have hy' : |y|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) hy
    refine (add_le_add (mul_le_mul hx ih (abs_nonneg _) zero_le_one)
      (mul_le_mul_of_nonneg_right hy' (abs_nonneg _))).trans ?_
    rw [Nat.cast_succ]
    apply le_of_eq
    ring


theorem shifted_bound (h : d < n) (hk : k ≤ n) :
    |lam n d k - (rho n d)^k| ≤ 2*(k:ℝ)^2/n ∧
    |lam n (d+1) k - (rho n d)^k| ≤ 2*(k:ℝ)^2/n := by
  have hn : 0 < n := by omega
  have l := lam_low hn h.le (abs_lam_le h.le) k hk
  have r := lam_low hn h (abs_lam_le h) k hk
  have hp := pow_diff (abs_rho_le hn h) (abs_rho_le hn h.le) k
  rw [show rho n (d+1)-rho n d = -(2/(n:ℝ)) by unfold rho; push_cast; ring,
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2/(n:ℝ)), ← mul_div_assoc] at hp
  have a : (k:ℝ)*(k-1:ℕ) + k*2 ≤ 2*(k:ℝ)^2 := by
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one,Nat.cast_succ]; nlinarith [(Nat.cast_nonneg (α := ℝ) k)]
  constructor
  · exact l.trans (div_le_div_of_nonneg_right (by linarith : (k:ℝ)*(k-1:ℕ) ≤ 2*(k:ℝ)^2)
      (by positivity))
  · refine (abs_sub_le _ (rho n (d+1)^k) _).trans ((add_le_add r hp).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right a (by positivity)

def adjacent (n d k : ℕ) := (lam n d k + lam n (d+1) k)/2

theorem adj_low (h : d < n) (hk : k ≤ n) :
    |adjacent n d k - (rho n d)^k| ≤ 2*(k:ℝ)^2/n := by
  obtain ⟨l,r⟩ := shifted_bound h hk
  unfold adjacent
  rw [abs_le] at l r ⊢
  constructor <;> linarith

theorem adj_high (h : d < n) (hk : k ≤ n) :
    |adjacent n d (n-k)| ≤ 2*(k:ℝ)^2/n := by
  obtain ⟨l,r⟩ := shifted_bound h hk
  have he : adjacent n d (n-k) = (-1)^d * ((lam n d k - lam n (d+1) k)/2) := by
    rw [adjacent, lam_flip d hk, lam_flip (d+1) hk, pow_succ]
    ring
  rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_le] at l r ⊢
  constructor <;> linarith

theorem rate_le {η : ℝ} (hη : 0 < η) (hn : 0 < n) (hl : η*n ≤ d)
    (hu : (d:ℝ) ≤ (1-η)*n) :
    qRate n d ≤ 1-η ∧ |rho n d| ≤ 1-η := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have a := (le_div_iff₀ hp).mpr hl
  have b := (div_le_iff₀ hp).mpr hu
  unfold qRate rho
  rw [mul_div_assoc, abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  · constructor <;> linarith

end Sharp
