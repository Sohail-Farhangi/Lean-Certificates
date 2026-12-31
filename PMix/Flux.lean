module

public import PMix.Transverse

/-! # Two consequences of the transverse inverse estimate -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} [NeZero k] {x y : Row k} {J M N : Square k} {δ : ℝ}

def flux (M : Square k) (x y : Row k) :=
  ‖cross (x ᵥ* M) (y ᵥ* M)‖ / total (x ᵥ* M)

theorem Preserves.control (h : Preserves J M) (hJ : Jᵀ = -J) (hu : IsUnit J)
    (hδ : 0 < δ) (hx : ∀ i, 0 ≤ x i) (ht : 1 ≤ total x) (hs : Spread x δ)
    (hM : Nonneg M) (hm : 0 < size M) (y : Row k) :
    ∃ t : ℝ, ‖y - t • x‖ ≤ factor J δ *
      ((k * flux M x y) * second M + |pair J y x|) := by
  let t := total (y ᵥ* M) / total (x ᵥ* M)
  have ht' := zero_lt_one.trans_le ht
  have hp := (show 0 < δ * total x * size M by positivity).trans_le (hM.lower hs)
  refine ⟨t,(h.inverse_estimate hJ hu hδ hx ht hs hM hm y t).trans ?_⟩
  have hq : ‖(y - t • x) ᵥ* M‖ ≤ k * flux M x y := by
    rw [sub_vecMul,smul_vecMul,flux,← mul_div_assoc]
    exact bound_center hp _
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hq hM.second_ge) le_rfl)
    (factor_pos _ hδ).le

theorem Preserves.transverse (h : Preserves J M) (hJ : Jᵀ = -J) (hu : IsUnit J)
    (hδ : 0 < δ) (hx : ∀ i, 0 ≤ x i) (ht : total x = 1) (hs : Spread x δ)
    (hM : Nonneg M) (hm : 0 < size M)
    (hn : ‖cross x y‖ = 1) (hp : pair J y x = 0) :
    1 ≤ 2 * factor J δ * k * flux M x y * second M := by
  obtain ⟨t,he⟩ := h.control hJ hu hδ hx ht.ge hs hM hm y
  rw [hp,abs_zero,add_zero] at he
  have hi := bound_cross x (y - t • x)
  rw [cross_sub_smul,hn] at hi
  have hn' := (norm_total hx).trans_eq ht
  calc
    _ ≤ 2 * 1 * (factor J δ * ((k * flux M x y) * second M)) :=
      hi.trans (mul_le_mul (by gcongr) he (norm_nonneg _) (by norm_num))
    _ = _ := by ring

end PMix.Wedge
