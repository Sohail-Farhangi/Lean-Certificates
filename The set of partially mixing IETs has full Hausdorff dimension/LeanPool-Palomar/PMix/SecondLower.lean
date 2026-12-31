module

public import PMix.PrefixDrift

/-! # A uniform lower bound for the normalized maximum minor -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {x y : Row k} {M J : Square k} {δ : ℝ}

theorem expand_right (x y : Row k) (M : Square k) (a b : Fin k) :
    cross x (y ᵥ* M) a b = ∑ i, y i * cross x (M.row i) a b := by
  simp only [cross,vecMul,dotProduct,row_apply,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

theorem norm_two_image (hx : ∀ i, 0 ≤ x i) (y : Row k) (M : Square k) :
    ‖cross (x ᵥ* M) (y ᵥ* M)‖ ≤ k * (‖y‖ * (total x * ‖minors M‖)) := by
  have ht := sum_nonneg (s := univ) (fun i _ ↦ hx i)
  change 0 ≤ total x at ht
  apply bound_blade (by positivity)
  intro a b
  rw [expand_right]
  apply bound_sum
  intro i
  rw [abs_mul]
  exact mul_le_mul (abs_entry _ _) ((abs_blade _ _ _).trans (cross_vec_row_le hx M i))
    (abs_nonneg _) (norm_nonneg _)

theorem flux_upper_one (hm : 0 < size M) (v : Row k) :
    flux M 1 v ≤ k * (‖v‖ * k) * second M := by
  rw [flux,size_eq]
  have hh := norm_two_image (x := (1 : Row k)) (fun _ ↦ zero_le_one) v M
  have he : total (1 : Row k) = k := by simp [total]
  rw [he] at hh
  apply (div_le_div_of_nonneg_right hh hm.le).trans_eq
  unfold second
  ring

def Transverse (J : Square k) := ∃ v : Row k, cross 1 v ≠ 0 ∧ pair J v 1 = 0

variable [NeZero k]

theorem transverse_size (hJ : Jᵀ = -J) (hu : IsUnit J) (ht : Transverse J)
    (hδ : 0 < δ) (hd : δ * k ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : Square k, Controlled J δ M → c ≤ second M := by
  obtain ⟨v,hv,hp⟩ := ht
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from NeZero.pos k)
  have h1 : total (1 : Row k) = k := by simp [total]
  have hf := factor_pos J hδ
  let F := 2 * ‖(1 : Row k)‖ * factor J δ * k * (k * (‖v‖ * k))
  have hF : 0 ≤ F := by unfold F; positivity
  have h0 : 0 < ‖cross 1 v‖ := norm_pos_iff.mpr hv
  refine ⟨min 1 (‖cross 1 v‖ / (F+1)),lt_min zero_lt_one (by positivity),?_⟩
  intro M hm
  rcases le_total 1 (second M) with h|h
  · exact (min_le_left _ _).trans h
  obtain ⟨t,he⟩ := hm.symp.control hJ hu hδ (x := 1) (fun _ ↦ zero_le_one)
    (hk.trans_eq h1.symm) (fun _ ↦ by rw [h1]; exact hd) hm.nonneg hm.pos v
  rw [hp,abs_zero,add_zero] at he
  have hi := bound_cross 1 (v - t • 1)
  rw [cross_sub_smul] at hi
  have hh := hm.nonneg.second_ge
  apply (min_le_right _ _).trans
  rw [div_le_iff₀ (by positivity : 0 < F + 1)]
  apply hi.trans
  calc
    _ ≤ 2 * ‖(1 : Row k)‖ * (factor J δ *
        (k * (k * (‖v‖ * k) * second M) * second M)) := by
      apply mul_le_mul_of_nonneg_left (he.trans _) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (flux_upper_one hm.pos v)
          (Nat.cast_nonneg _)) hh) hf.le
    _ = second M * (F * second M) := by unfold F; ring
    _ ≤ second M * (F+1) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right hF h).trans (le_add_of_nonneg_right zero_le_one)) hh

end PMix.Wedge
