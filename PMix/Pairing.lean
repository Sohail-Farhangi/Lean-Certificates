module

public import PMix.Blade

/-! # The alternating pairing and reconstruction from coordinate tests -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {x y : Row k} {J M N : Square k}

def pair (J : Square k) (x y : Row k) := (x ᵥ* J) ⬝ᵥ y

def Preserves (J M : Square k) := M * J * Mᵀ = J

def bound (M : Square k) := 1 + ‖fun i j ↦ M i j‖

theorem bound_pos (M : Square k) : 0 < bound M :=
  add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)

theorem bound_entry (M : Square k) (i j : Fin k) : |M i j| ≤ bound M :=
  (abs_blade (fun i j ↦ M i j) i j).trans (le_add_of_nonneg_left zero_le_one)

theorem vec_norm (M : Square k) (x : Row k) : ‖x ᵥ* M‖ ≤ k * (‖x‖ * bound M) := by
  have hp := bound_pos M
  apply bound_row (by positivity)
  intro i
  simp only [vecMul,dotProduct]
  apply bound_sum
  intro j
  rw [abs_mul]
  exact mul_le_mul (abs_entry x j) (bound_entry M j i) (abs_nonneg _) (norm_nonneg _)

theorem pair_norm (J : Square k) (x y : Row k) :
    |pair J x y| ≤ k * (k * (‖x‖ * bound J) * ‖y‖) := by
  unfold pair dotProduct
  apply bound_sum
  intro i
  rw [abs_mul]
  exact mul_le_mul ((abs_entry _ _).trans (vec_norm J x)) (abs_entry _ _)
    (abs_nonneg _) ((norm_nonneg _).trans (vec_norm J x))

theorem pair_nondeg (hJ : IsUnit J) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, |pair J x (Pi.single i 1)| ≤ C) :
    ‖x‖ ≤ k * (C * bound J⁻¹) := by
  have he : ‖x ᵥ* J‖ ≤ C := by
    apply bound_row hc
    intro i
    simpa only [pair,dotProduct_single,mul_one] using h i
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  calc
    _ = ‖(x ᵥ* J) ᵥ* J⁻¹‖ := by
      rw [vecMul_vecMul,mul_nonsing_inv _ hdet,vecMul_one]
    _ ≤ _ := (vec_norm _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he (bound_pos _).le) (Nat.cast_nonneg _))

theorem Preserves.apply (h : Preserves J M) (x y : Row k) :
    pair J (x ᵥ* M) (y ᵥ* M) = pair J x y := by
  unfold pair
  unfold Preserves at h
  rw [← Matrix.mulVec_transpose M y,Matrix.dotProduct_mulVec,vecMul_vecMul,
      vecMul_vecMul,← Matrix.mul_assoc,h]

theorem Preserves.mul (h : Preserves J M) (g : Preserves J N) :
    Preserves J (M*N) := by
  unfold Preserves at *
  rw [transpose_mul,Matrix.mul_assoc M N J,← Matrix.mul_assoc _ Nᵀ,
      Matrix.mul_assoc M,g,h]

theorem pair_sub_right (J : Square k) (x y z : Row k) (t : ℝ) :
    pair J x (y - t • z) = pair J x y - t * pair J x z := by
  rw [pair,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rfl

theorem pair_sub_left (J : Square k) (x y z : Row k) (t : ℝ) :
    pair J (x - t • z) y = pair J x y - t * pair J z y := by
  rw [pair,sub_vecMul,smul_vecMul,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  rfl

theorem pair_diag (hJ : Jᵀ = -J) (x : Row k) : pair J x x = 0 := by
  have he : pair J x x = -pair J x x := by
    unfold pair
    calc
      _ = x ⬝ᵥ (J *ᵥ x) := (Matrix.dotProduct_mulVec x J x).symm
      _ = (J *ᵥ x) ⬝ᵥ x := dotProduct_comm _ _
      _ = _ := by rw [← Matrix.mulVec_transpose J x,hJ,neg_mulVec,neg_dotProduct,neg_neg]
  linarith

end PMix.Wedge
