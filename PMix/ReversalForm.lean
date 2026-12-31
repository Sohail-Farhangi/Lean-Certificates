module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The intersection form at reversal (§§2, 4.1)

The column differences are sums of two successive coordinate vectors.
In even dimension the image also contains the constant vector, by applying
the form to alternating signs. Hence every basis vector has a preimage.
This proves unimodularity directly over the integers and, more generally,
invertibility over any commutative coefficient ring.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix

namespace PMix.Reversal

variable (R : Type*) [CommRing R] {d n : ℕ}

/-- The intersection matrix for top order `0,...,d-1` and its reverse. -/
def form (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ if i < j then 1 else if j < i then -1 else 0

@[simp] theorem form_diag (i : Fin d) : form R d i i = 0 := by
  simp [form]

theorem form_above {i j : Fin d} (h : i < j) : form R d i j = 1 := by
  simp [form, h]

theorem form_below {i j : Fin d} (h : j < i) : form R d i j = -1 := by
  simp [form, h, h.not_gt]

theorem form_flip (i j : Fin d) : form R d j i = -form R d i j := by
  rcases lt_trichotomy i j with h|h|h
  · rw [form_above R h, form_below R h]
  · simp [h]
  · rw [form_above R h, form_below R h, neg_neg]

@[simp] theorem transpose_form (d : ℕ) : (form R d)ᵀ = -form R d :=
  Matrix.ext fun i j ↦ form_flip R i j

theorem form_col_diff (j : Fin n) :
    (form R (n+1)).col j.succ - (form R (n+1)).col j.castSucc =
      Pi.single j.castSucc 1 + Pi.single j.succ 1 := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, col_apply, Pi.single_apply]
  have h : j.castSucc < j.succ := Fin.castSucc_lt_succ
  rcases lt_trichotomy i j.castSucc with h₁|h₁|h₁
  · simp [form_above R h₁, form_above R (h₁.trans h), h₁.ne, (h₁.trans h).ne]
  · subst i
    simp [form_above R h, h.ne]
  · rcases eq_or_lt_of_le (show j.succ ≤ i from h₁) with h₂|h₂
    · subst i
      simp [form_below R h, h.ne']
    · simp [form_below R h₁, form_below R h₂, h₁.ne', h₂.ne']

theorem form_mulVec_diff (i : Fin n) (x : Fin (n+1) → R) :
    (form R (n+1) *ᵥ x) i.castSucc - (form R (n+1) *ᵥ x) i.succ =
      x i.castSucc + x i.succ := by
  have he : (form R (n+1)).row i.castSucc - (form R (n+1)).row i.succ =
      Pi.single i.castSucc 1 + Pi.single i.succ 1 := by
    rw [← form_col_diff]
    funext j
    simp only [Pi.sub_apply, row_apply, col_apply, form_flip R i.castSucc j,
      form_flip R i.succ j, sub_neg_eq_add, neg_add_eq_sub]
  change ((form R (n+1)).row i.castSucc ⬝ᵥ x) - ((form R (n+1)).row i.succ ⬝ᵥ x) = _
  rw [← sub_dotProduct, he, add_dotProduct, single_dotProduct, single_dotProduct,
    one_mul, one_mul]

theorem form_alternating (hd : Even (n+1)) (i : Fin (n+1)) :
    (form R (n+1) *ᵥ (fun j ↦ (-1 : R) ^ j.val)) i = -1 := by
  induction i using Fin.induction with
  | zero =>
    have hs := Fin.sum_neg_one_pow R (n+1)
    rw [ite_eq_left hd, Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero, pow_zero] at hs
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [form_diag, zero_mul, zero_add,
      form_above R (Fin.succ_pos _), one_mul]
    exact eq_neg_of_add_eq_zero_right hs
  | succ i ih =>
    have h := form_mulVec_diff R i (fun j ↦ (-1 : R) ^ j.val)
    rw [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, add_neg_cancel,
      sub_eq_zero] at h
    exact h.symm.trans ih

/-- Construct preimages without dividing by any scalar. -/
theorem form_preimage (hd : Even (n+1)) (i : Fin (n+1)) :
    ∃ x : Fin (n+1) → R, form R (n+1) *ᵥ x = Pi.single i 1 := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨Pi.single 0 1 - fun j ↦ (-1 : R) ^ j.val, ?_⟩
    rw [mulVec_sub, mulVec_single_one]
    funext j
    rw [Pi.sub_apply, form_alternating R hd, col_apply]
    rcases eq_or_lt_of_le (Fin.zero_le j) with h|h
    · subst j
      simp
    · simp [form_below R h, h.ne']
  | succ i ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨Pi.single i.succ 1 - Pi.single i.castSucc 1 - x, ?_⟩
    rw [mulVec_sub, mulVec_sub, hx, mulVec_single_one, mulVec_single_one,
      form_col_diff, add_sub_cancel_left]

theorem form_isUnit (hd : Even d) : IsUnit (form R d) := by
  cases d with
  | zero =>
    exact IsUnit.of_mul_eq_one 1 (by ext i; exact Fin.elim0 i)
  | succ n =>
    choose cols hcols using form_preimage R hd
    refine IsUnit.of_mul_eq_one (Matrix.of cols)ᵀ (Matrix.ext fun i j ↦ ?_)
    rw [one_eq_pi_single, Pi.single_comm, ← hcols j]
    rfl

theorem form_det_isUnit (hd : Even d) : IsUnit (form R d).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (form_isUnit R hd)

end PMix.Reversal
