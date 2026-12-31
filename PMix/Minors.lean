module

public import PMix.Blade

/-! # Coordinate size and minors of a nonnegative matrix -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {x y : Row k} {M N : Square k}

def size (M : Square k) := ∑ i, total (M.row i)

def minors (M : Square k) := fun i j ↦ cross (M.row i) (M.row j)

def second (M : Square k) := ‖minors M‖ / size M

def Nonneg (M : Square k) := ∀ i j, 0 ≤ M i j

def Spread (x : Row k) (δ : ℝ) := ∀ i, δ * total x ≤ x i

theorem total_vec (x : Row k) (M : Square k) :
    total (x ᵥ* M) = ∑ i, x i * total (M.row i) := by
  simp only [total,vecMul,dotProduct,row_apply,mul_sum]
  rw [sum_comm]

theorem size_eq (M : Square k) : total ((1 : Row k) ᵥ* M) = size M := by
  simp [size,total_vec]

theorem Nonneg.row (h : Nonneg M) (i) : 0 ≤ total (M.row i) :=
  Finset.sum_nonneg fun j _ ↦ h i j

theorem Nonneg.vec (h : Nonneg M) (hx : ∀ i, 0 ≤ x i) (j) : 0 ≤ (x ᵥ* M) j :=
  by
    simp only [vecMul,dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (h i j)

theorem Nonneg.size_ge (h : Nonneg M) : 0 ≤ size M := sum_nonneg fun i _ ↦ h.row i

theorem Nonneg.second_ge (h : Nonneg M) : 0 ≤ second M :=
  div_nonneg (norm_nonneg _) h.size_ge

theorem Nonneg.lower (h : Nonneg M) {δ : ℝ} (hx : Spread x δ) :
    δ * total x * size M ≤ total (x ᵥ* M) := by
  rw [size,total_vec,mul_sum]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx i) (h.row i)

theorem Nonneg.upper (h : Nonneg M) (hx : ∀ i, 0 ≤ x i) :
    total (x ᵥ* M) ≤ total x * size M := by
  rw [size,total_vec,mul_sum]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (single_le_sum (fun j _ ↦ hx j) (mem_univ i)) (h.row i)

theorem minor_le (M : Square k) (i j a b : Fin k) :
    |cross (M.row i) (M.row j) a b| ≤ ‖minors M‖ :=
  (abs_blade (minors M i j) _ _).trans
    ((norm_le_pi_norm (minors M i) j).trans (norm_le_pi_norm (minors M) i))

theorem minor_flip (M : Square k) (i j a b : Fin k) :
    cross (M.row i) (M.row j) a b = cross (M.col a) (M.col b) i j := by
  simp only [cross, row_apply,col_apply]
  ring

theorem cross_vec_row (x : Row k) (M : Square k) (j a b : Fin k) :
    cross (x ᵥ* M) (M.row j) a b = ∑ i, x i * cross (M.row i) (M.row j) a b := by
  simp only [cross,vecMul,dotProduct,row_apply,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

theorem cross_vec_row_le (hx : ∀ i, 0 ≤ x i) (M : Square k) (j : Fin k) :
    ‖cross (x ᵥ* M) (M.row j)‖ ≤ total x * ‖minors M‖ := by
  have ht : 0 ≤ total x := sum_nonneg fun i _ ↦ hx i
  apply bound_blade (by positivity)
  intro a b
  rw [cross_vec_row,total,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ ↦ ?_
  rw [abs_mul,abs_of_nonneg (hx i)]
  exact mul_le_mul_of_nonneg_left (minor_le M i j a b) (hx i)

theorem center_row_le {δ : ℝ} (hδ : 0 < δ) (hx : ∀ i, 0 ≤ x i)
    (ht : 0 < total x) (hs : Spread x δ)
    (h : Nonneg M) (hm : 0 < size M) (j : Fin k) :
    ‖center (x ᵥ* M) (M.row j)‖ ≤ k * second M / δ := by
  have hl := h.lower hs
  have hp : 0 < δ * total x * size M := by positivity
  apply (bound_center (hp.trans_le hl) _).trans
  calc
    _ ≤ k * (total x * ‖minors M‖) / (δ * total x * size M) := by
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cross_vec_row_le hx M j)
        (Nat.cast_nonneg k)) (hp.trans_le hl).le).trans
        (div_le_div_of_nonneg_left (by positivity) hp hl)
    _ = _ := by unfold second; field_simp

end PMix.Wedge
