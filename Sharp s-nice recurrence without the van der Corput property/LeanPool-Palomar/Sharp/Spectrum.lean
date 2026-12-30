module

public import Sharp.Walsh
public import Sharp.Sphere
public import Sharp.Noise

/-! # The exact spectrum of Hamming spheres and independent noise -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

variable {n : ℕ}

theorem prod_weights {M : Type*} [CommMonoid M] (x : Cube n) (a b : M) :
    (∏ i, if x i ≠ 0 then a else b) = a ^ wt x * b ^ (n - wt x) := by
  rw [prod_ite, prod_const, prod_const]
  have h := card_filter_add_card_filter_not (s := univ) (fun i => x i ≠ 0)
  rw [card_univ, Fintype.card_fin] at h
  unfold wt
  congr 2
  omega

open Polynomial in
theorem Kpol_sum (x : Cube n) :
    (∑ z : Cube n, C (wal x z) * X ^ wt z) = Kpol n (wt x) := by
  let f := fun i (b : Bit) => C (sgn (x i * b)) * (if b ≠ 0 then (X : ℝ[X]) else 1)
  have e (z : Cube n) : C (wal x z) * X ^ wt z = ∏ i, f i (z i) := by
    unfold f wal
    rw [prod_mul_distrib, prod_weights, one_pow, mul_one, map_prod]
  have g (i : Fin n) : ∑ b, f i b = if x i ≠ 0 then (1-X : ℝ[X]) else 1+X := by
    rw [sum_bit]
    rcases cases_bit (x i) with h|h <;> simp [f,h, sub_eq_add_neg]
  simp_rw [e]
  rw [← Fintype.prod_sum f]
  simp_rw [g]
  exact prod_weights x _ _

theorem Kpol_coeff (x : Cube n) (d : ℕ) :
    (Kpol n (wt x)).coeff d = ∑ z : Cube n, if wt z = d then wal x z else 0 := by
  rw [← Kpol_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, eq_comm (a := d)]

theorem sphere_card (n d : ℕ) : #{x : Cube n | wt x = d} = n.choose d := by
  have h := Kpol_coeff (0 : Cube n) d
  rw [wt_eq_zero.mpr rfl, Kpol, pow_zero, one_mul, Nat.sub_zero,
    Polynomial.coeff_one_add_X_pow] at h
  simp only [zero_wal, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

theorem realize_wt {k : ℕ} (hk : k ≤ n) : ∃ x : Cube n, wt x = k := by
  obtain ⟨x,hx⟩ := card_pos.mp ((sphere_card n k).symm ▸ Nat.choose_pos hk :
    0 < #{x : Cube n | wt x = k})
  exact ⟨x,(mem_filter.mp hx).2⟩


theorem abs_lam_le {d : ℕ} (hd : d ≤ n) (k : ℕ) (hk : k ≤ n) :
    |lam n d k| ≤ 1 := by
  obtain ⟨x,rfl⟩ := realize_wt hk
  have hp : (0:ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
  rw [lam, Kpol_coeff, ← sum_filter, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp [wal_abs, sphere_card]

theorem wt_flip (x : Cube n) : wt (x+1) = n - wt x := by
  have h (i : Fin n) : (x+1) i ≠ 0 ↔ ¬ x i ≠ 0 := by
    rcases cases_bit (x i) with h|h <;> simp [h]
  have he := card_filter_add_card_filter_not (s := univ) (fun i => x i ≠ 0)
  rw [card_univ, Fintype.card_fin] at he
  unfold wt
  simp_rw [h]
  omega

theorem wal_one (z : Cube n) : wal 1 z = (-1)^wt z := by
  have h (i : Fin n) : sgn ((1 : Cube n) i * z i) = if z i ≠ 0 then -1 else 1 := by
    simp [sgn]
  unfold wal
  simp_rw [h]
  rw [prod_weights, one_pow, mul_one]

theorem lam_flip (d : ℕ) {k : ℕ} (hk : k ≤ n) :
    lam n d (n-k) = (-1)^d * lam n d k := by
  obtain ⟨x,rfl⟩ := realize_wt hk
  rw [← wt_flip, lam, lam, Kpol_coeff, Kpol_coeff, ← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases h : wt z = d
  · simp [h, wal_comm (x+1) z, wal_add, wal_comm z 1, wal_one, wal_comm z x, mul_comm]
  · simp [h]

def sphereMass (d : ℕ) (z : Cube n) : ℝ := if wt z = d then 1 / n.choose d else 0

def sphereAvg (d : ℕ) (f : Cube n → ℝ) : Cube n → ℝ := conv (sphereMass d) f

theorem sphere_spectrum (d : ℕ) (f : Cube n → ℝ) (x : Cube n) :
    coeff (sphereAvg d f) x = lam n d (wt x) * coeff f x := by
  rw [sphereAvg, conv_coeff, lam, Kpol_coeff, sum_div]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases h : wt z = d <;> simp [sphereMass,h,div_eq_mul_inv,mul_comm]

theorem noise_spectrum (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    coeff (noise ρ f) x = ρ ^ wt x * coeff f x := by
  change coeff (conv (noiseMass ρ) f) x = _
  rw [conv_coeff]
  congr 1
  let g := fun i b => coin ρ b * sgn (i*b)
  have e (i : Bit) : g i 0 + g i 1 = if i ≠ 0 then ρ else 1 := by
    rcases cases_bit i with rfl|rfl <;> simp [g,coin] <;> ring
  simp only [noiseMass, wal, ← prod_mul_distrib]
  rw [cube_prod_sum x g]
  simp_rw [e]
  rw [prod_weights, one_pow, mul_one]

end Sharp
