module

public import Sharp.Estimates
public import Sharp.LogError

/-! # Uniform comparison of adjacent sphere averages with independent noise -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

variable {n d k : ℕ} {η : ℝ}

def compareC (η : ℝ) := 2*(2/η)^2 + 2

theorem compareC_pos (η : ℝ) : 0 < compareC η := by unfold compareC; positivity

theorem eigen_comparison (hη : 0 < η) (hn : 0 < n)
    (hlog : 1 ≤ log ((n:ℝ)+1))
    (hl : η*n ≤ d) (hu : (d:ℝ)+1 ≤ (1-η)*n) (hk : k ≤ n) :
    |adjacent n d k - rho n d ^ k| ≤ compareC η * logErr n := by
  let c := 2/η * log ((n:ℝ)+1)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hd : 0 < d := by exact_mod_cast (show (0:ℝ) < d from (mul_pos hη hp).trans_le hl)
  have hd' : d+1 < n := by
    exact_mod_cast (show (d:ℝ)+1 < n from hu.trans_lt (by nlinarith))
  obtain ⟨hq,hr⟩ := rate_le hη hn hl (by linarith)
  have hq' := (rate_le (d := d+1) hη hn (by push_cast; linarith) (by push_cast; linarith)).1
  have hb : 2*c^2/n + 2*(1/(n:ℝ)) ≤ compareC η * logErr n := by
    unfold compareC logErr c
    field_simp
    nlinarith [sq_nonneg (log ((n:ℝ)+1) - 1)]
  apply le_trans _ hb
  have hlc {j : ℕ} (hj : (j:ℝ) ≤ c) : 2*(j:ℝ)^2/n ≤ 2*c^2/n :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj _) (by norm_num))
      (by positivity)
  rcases le_total (k:ℝ) c with lo|hi
  · exact ((adj_low (by omega) hk).trans (hlc lo)).trans (le_add_of_nonneg_right (by positivity))
  have rh : |rho n d ^ k| ≤ 1/(n:ℝ) := by
    rw [abs_pow]
    exact (le_mul_of_one_le_left (by positivity) (by linarith : (1:ℝ) ≤ n+1)).trans
      (pow_decay hn hη (abs_nonneg _) hr hi)
  apply (abs_sub _ _).trans
  rcases le_total ((n-k:ℕ):ℝ) c with hj|hj
  · have hh := (adj_high (d := d) (n := n) (k := n-k) (by omega) (by omega)).trans (hlc hj)
    rw [Nat.sub_sub_self hk] at hh
    linarith [show (0:ℝ) < 1/n by positivity]
  · have hmid : c ≤ ((min k (n-k) : ℕ):ℝ) := by
      rw [Nat.cast_min]; exact le_min hi hj
    have hlm := (lam_middle hd (by omega) hk).trans (pow_decay hn hη (qRate_nn n d) hq hmid)
    have hrm := (lam_middle (by omega : 0 < d+1) hd' hk).trans
      (pow_decay hn hη (qRate_nn n (d+1)) hq' hmid)
    have ha : |adjacent n d k| ≤ 1/(n:ℝ) := by
      unfold adjacent
      rw [abs_le] at hlm hrm ⊢
      constructor <;> linarith
    linarith [show (0:ℝ) ≤ 2*c^2/n by positivity]


def diffOp (d : ℕ) (f : Cube n → ℝ) (x : Cube n) :=
  (sphereAvg d f x + sphereAvg (d+1) f x)/2 - noise (rho n d) f x

theorem diffOp_coeff (d : ℕ) (f : Cube n → ℝ) (x : Cube n) :
    coeff (diffOp d f) x = (adjacent n d (wt x) - (rho n d)^wt x) * coeff f x := by
  rw [sub_mul, adjacent, div_mul_eq_mul_div, add_mul, ← noise_spectrum, ← sphere_spectrum,
    ← sphere_spectrum]
  simp only [coeff, dot, avg, diffOp, sub_mul, div_mul_eq_mul_div, add_mul,
    sum_sub_distrib, sum_add_distrib, ← sum_div]
  ring

def rms (f : Cube n → ℝ) := Real.sqrt (dot f f)

theorem rms_comparison {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ k ≤ n, |adjacent n d k - rho n d ^ k| ≤ ε) (f : Cube n → ℝ) :
    rms (diffOp d f) ≤ ε * rms f := by
  rw [rms, rms, parseval_cube, parseval_cube, ← Real.sqrt_sq he, ← Real.sqrt_mul (sq_nonneg _),
    mul_sum]
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro x _
  rw [diffOp_coeff, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((h _ (wt_le x)).trans (le_abs_self _)))
    (sq_nonneg _)

theorem form_comparison {ε : ℝ}
    (h : ∀ k ≤ n, |adjacent n d k - rho n d ^ k| ≤ ε) (f : Cube n → ℝ) :
    |dot f (diffOp d f)| ≤ ε * dot f f := by
  rw [dot_expand, parseval_cube, mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [diffOp_coeff, mul_left_comm, ← sq, abs_mul, abs_of_nonneg (sq_nonneg (coeff f x))]
  exact mul_le_mul_of_nonneg_right (h _ (wt_le x)) (sq_nonneg _)

/-- Lemma A.4, with operator norm written as a homogeneous bound on all vectors. -/
theorem operator_comparison (hη : 0 < η) (_hη' : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, η*n ≤ d → (d:ℝ)+1 ≤ (1-η)*n →
      ∀ f : Cube n → ℝ, rms (diffOp d f) ≤ C * logErr n * rms f ∧
        |dot f (diffOp d f)| ≤ C * logErr n * dot f f := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (large_n η hη)
  refine ⟨compareC η, compareC_pos _, N, ?_⟩
  intro n hn d hl hu f
  obtain ⟨hp,hlog,_⟩ := hN n hn
  have h := fun k (hk : k ≤ n) => eigen_comparison hη hp hlog hl hu hk
  exact ⟨rms_comparison (mul_nonneg (compareC_pos _).le (logErr_nonneg _)) h f,
    form_comparison h f⟩

end Sharp
