module

public import PMix.Minors

/-! # Recovering all minors from testing against the sum of rows -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {M : Square k} {C : ℝ}

theorem Nonneg.row_le (h : Nonneg M) (i a : Fin k) :
    M i a ≤ ((1 : Row k) ᵥ* M) a := by
  simp only [vecMul,dotProduct,Pi.one_apply,one_mul]
  exact single_le_sum (fun j _ ↦ h j a) (mem_univ _)

theorem cross_eliminate {x y z : Row k} (a b : Fin k)
    (hx : 0 ≤ x a) (hy : 0 ≤ y a) (h₁ : x a ≤ z a) (h₂ : y a ≤ z a)
    (h₃ : |cross z x a b| ≤ C) (h₄ : |cross z y a b| ≤ C) :
    |cross x y a b| ≤ 2 * C := by
  have hc := (abs_nonneg _).trans h₃
  rcases (hx.trans h₁).eq_or_lt with h|h
  · have ha := le_antisymm (h₁.trans_eq h.symm) hx
    have hb := le_antisymm (h₂.trans_eq h.symm) hy
    simp only [cross,ha,hb,zero_mul,mul_zero,sub_zero,abs_zero]
    positivity
  apply le_of_mul_le_mul_left _ h
  nth_rw 1 [← abs_of_pos h]
  rw [← abs_mul]
  have he : z a * cross x y a b = x a * cross z y a b - y a * cross z x a b := by
    simp only [cross]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]
  exact (add_le_add (mul_le_mul h₁ h₄ (abs_nonneg _) h.le)
    (mul_le_mul h₂ h₃ (abs_nonneg _) h.le)).trans_eq (by ring)

theorem Nonneg.second_le (h : Nonneg M) (hm : 0 < size M)
    (hc : 0 ≤ C) (he : ∀ j, ∃ t : ℝ, ‖M.row j - t • ((1 : Row k) ᵥ* M)‖ ≤ C) :
    second M ≤ 4 * C := by
  let z := (1 : Row k) ᵥ* M
  have hz : ‖z‖ ≤ size M := (norm_total (h.vec (x := 1) fun _ ↦ zero_le_one)).trans_eq
    (size_eq M)
  have h₀ (j a b : Fin k) : |cross z (M.row j) a b| ≤ 2 * size M * C := by
    obtain ⟨t,ht⟩ := he j
    have he' := bound_cross z (M.row j - t • z)
    rw [cross_sub_smul] at he'
    exact ((abs_blade _ _ _).trans he').trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) ht
        (norm_nonneg _) (by positivity))
  rw [second, div_le_iff₀ hm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  apply bound_blade (by positivity)
  intro a b
  apply (cross_eliminate a b (h i a) (h j a) (h.row_le i a) (h.row_le j a)
    (h₀ i a b) (h₀ j a b)).trans_eq
  ring

end PMix.Wedge
