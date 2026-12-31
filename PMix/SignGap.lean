module

public import PMix.SignFamily

/-! # A quantitative lower bound for a strict integral sign -/
@[expose] public section
noncomputable section
open PMix.Wedge Matrix Finset
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {x v : Row k} {M : Square k}

theorem Grid.dot (hx : Grid x) (hv : Grid v) :
    ∃ a : ℤ, x ⬝ᵥ v = a := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hv
  exact ⟨a ⬝ᵥ b,by simp [dotProduct,integerRow]⟩

theorem LatticeAction.dot (h : LatticeAction M) (hv : Grid v) (i : Fin k) :
    ∃ a : ℤ, (M *ᵥ v) i = a := by
  have hx : Grid (axis i) := by
    refine ⟨Pi.single i 1,?_⟩
    ext j
    simp [integerRow,axis,Pi.single_apply]
  have hm := (h _).mpr hx
  rw [axis_row] at hm
  exact hm.dot hv

theorem sign_gap [NeZero k] (h : LatticeAction M) (hv : Grid v)
    (hs : Signed (M *ᵥ v)) (hx : ∀ i, 0 ≤ x i) :
    total x ≤ |(x ᵥ* M) ⬝ᵥ v| := by
  obtain ⟨t,ht⟩ := hs
  have hp := abs_pos.mpr (left_ne_zero_of_mul (ht 0).ne')
  apply le_of_mul_le_mul_left _ hp
  rw [← Matrix.dotProduct_mulVec,← abs_mul]
  apply le_trans _ (le_abs_self _)
  rw [total,dotProduct,mul_sum,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_comm |t|,mul_left_comm t]
  apply mul_le_mul_of_nonneg_left _ (hx i)
  have he : 1 ≤ |(M *ᵥ v) i| := by
    obtain ⟨a,ha⟩ := h.dot hv i
    have hn := right_ne_zero_of_mul (ht i).ne'
    rw [ha] at hn ⊢
    have hu : a ≠ 0 := by exact_mod_cast hn
    exact_mod_cast (show (1:ℤ) ≤ |a| from abs_pos.mpr hu)
  apply (le_mul_of_one_le_right hp.le he).trans
  rw [← abs_mul,abs_of_pos (ht i)]

end PMix.Window
