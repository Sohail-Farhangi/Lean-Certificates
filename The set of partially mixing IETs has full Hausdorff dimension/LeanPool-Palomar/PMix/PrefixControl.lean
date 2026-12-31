module

public import PMix.Flux
public import PMix.Contrast

/-! # A suffix with bounded second expansion cannot erase a large prefix -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {J M S : Square k} {δ : ℝ}

theorem row_flux_bound (hw : 0 < size (S*M)) (j : Fin k) :
    flux M ((1 : Row k) ᵥ* S) (S.row j) ≤ k * second (S*M) := by
  have he : S.row j ᵥ* M = (S*M).row j := by
    funext i
    simp only [vecMul,dotProduct,Matrix.mul_apply,row_apply]
  rw [flux,vecMul_vecMul,he,size_eq,second,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hw.le
  have h := cross_vec_row_le (x := (1 : Row k)) (fun _ ↦ zero_le_one) (S*M) j
  simpa only [total,Pi.one_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] using h

theorem Preserves.row_pair (h : Preserves J S) (i : Fin k) :
    |pair J (S.row i) ((1 : Row k) ᵥ* S)| ≤ k * (k * bound J) := by
  have he := h.apply (Pi.single i 1) 1
  rw [Matrix.single_vecMul,one_smul] at he
  rw [he]
  have h₁ : ‖(Pi.single i 1 : Row k)‖ ≤ 1 := by
    apply bound_row zero_le_one
    intro j
    simp only [Pi.single_apply]
    split <;> norm_num
  have h₂ : ‖(1 : Row k)‖ ≤ 1 := bound_row zero_le_one (fun _ ↦ by simp)
  have h₃ := bound_pos J
  apply (pair_norm _ _ _).trans
  nth_rw 2 [← one_mul (bound J)]
  rw [← mul_one ((k : ℝ) * (1 * bound J))]
  gcongr

variable [NeZero k]

def undo (J : Square k) (δ u v : ℝ) :=
  4 * (factor J δ * (k * (k * v) * u + k * (k * bound J)))

theorem prefix_bound (hJ : Jᵀ = -J) (hu : IsUnit J)
    (hS : Preserves J S) (hM : Preserves J M)
    (hδ : 0 < δ) (hx : Nonneg S) (ht : 1 ≤ size S)
    (hs : Spread ((1 : Row k) ᵥ* S) δ)
    (h : Nonneg M) (hm : 0 < size M) (hw : 0 < size (S*M)) :
    second S ≤ undo J δ (second M) (second (S*M)) := by
  have hq : 0 ≤ second (S*M) := div_nonneg (norm_nonneg _) hw.le
  have hq' := h.second_ge
  have hb := bound_pos J
  have hf := factor_pos J hδ
  apply hx.second_le (zero_lt_one.trans_le ht) (by positivity)
  intro i
  obtain ⟨t,he⟩ := hM.control hJ hu hδ (hx.vec (x := 1) fun _ ↦ zero_le_one)
    (by rw [size_eq]; exact ht) hs h hm (S.row i)
  refine ⟨t,he.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hf.le
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (row_flux_bound hw i) (Nat.cast_nonneg _)) hq') (hS.row_pair i)

end PMix.Wedge
