module

public import PMix.Minors
public import PMix.Pairing

/-! # Inverse estimates transverse to a positive row

Test against the rows of M, after subtracting their component along
xM. In the alternating pairing the coefficient of that component is
exactly the old pairing, not an error proportional to the size of M.
-/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {x y z : Row k} {J M : Square k} {δ : ℝ}

theorem Preserves.coordinate (h : Preserves J M) (z : Row k) (i : Fin k) :
    pair J z (Pi.single i 1) = pair J (z ᵥ* M) (M.row i) := by
  have he := h.apply z (Pi.single i 1)
  rw [Matrix.single_vecMul,one_smul] at he
  exact he.symm

theorem Preserves.removed (h : Preserves J M) (hJ : Jᵀ = -J)
    (x y : Row k) (t : ℝ) (i : Fin k) :
    pair J (y - t • x) (Pi.single i 1) =
      pair J ((y - t • x) ᵥ* M) (center (x ᵥ* M) (M.row i)) +
        (total (M.row i) / total (x ᵥ* M)) * pair J y x := by
  rw [h.coordinate,center,pair_sub_right,h.apply,pair_sub_left J y x x,
    pair_diag hJ,mul_zero,sub_zero,sub_add_cancel]

theorem ratio_row_le (hδ : 0 < δ) (ht : 1 ≤ total x) (hs : Spread x δ)
    (h : Nonneg M) (hm : 0 < size M) (i : Fin k) :
    |total (M.row i) / total (x ᵥ* M)| ≤ δ⁻¹ := by
  have h1 := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hδ.le ht) hm.le).trans (h.lower hs)
  have hp := (mul_pos hδ hm).trans_le h1
  have hr : total (M.row i) ≤ size M :=
    single_le_sum (fun j _ ↦ h.row j) (mem_univ _)
  rw [abs_of_nonneg (div_nonneg (h.row i) hp.le),div_le_iff₀ hp,le_inv_mul_iff₀ hδ]
  exact (mul_le_mul_of_nonneg_left hr hδ.le).trans h1

def factor (J : Square k) (δ : ℝ) :=
  k * ((k * (k * (1 * bound J) * (k / δ)) + δ⁻¹) * bound J⁻¹)

theorem factor_pos [NeZero k] (J : Square k) (hδ : 0 < δ) : 0 < factor J δ := by
  have h := bound_pos J
  have h' := bound_pos J⁻¹
  have hk : 0 < k := NeZero.pos k
  unfold factor
  positivity

theorem Preserves.inverse_estimate
    (h : Preserves J M) (hJ : Jᵀ = -J) (hu : IsUnit J)
    (hδ : 0 < δ) (hx : ∀ i, 0 ≤ x i) (ht : 1 ≤ total x) (hs : Spread x δ)
    (hM : Nonneg M) (hm : 0 < size M) (y : Row k) (t : ℝ) :
    ‖y - t • x‖ ≤ factor J δ *
      (‖(y - t • x) ᵥ* M‖ * second M + |pair J y x|) := by
  have hb := bound_pos J
  have hi := bound_pos J⁻¹
  have hq := hM.second_ge
  let b := ‖(y - t • x) ᵥ* M‖
  have hb' : 0 ≤ b := norm_nonneg _
  let u := k * (k * (1 * bound J) * (k / δ))
  have hu' : 0 ≤ u := by unfold u; positivity
  have he (i : Fin k) :
      |pair J (y - t • x) (Pi.single i 1)| ≤ (u + δ⁻¹) * (b * second M + |pair J y x|) := by
    rw [h.removed hJ x y t i]
    apply (abs_add_le _ _).trans
    apply le_trans _ (show u * (b * second M) + δ⁻¹ * |pair J y x| ≤
        (u + δ⁻¹) * (b * second M + |pair J y x|) by
      rw [add_mul,mul_add,mul_add]
      exact add_le_add (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left (by positivity)))
    apply add_le_add
    · refine (pair_norm _ _ _).trans ?_
      have hc := center_row_le hδ hx (zero_lt_one.trans_le ht) hs hM hm i
      calc
        _ ≤ k * (k * (b * bound J) * (k * second M / δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
            (Nat.cast_nonneg _)
        _ = u * (b * second M) := by unfold u; ring
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ratio_row_le hδ ht hs hM hm i) (abs_nonneg _)
  apply (pair_nondeg hu (by positivity) he).trans_eq
  change k * ((u + δ⁻¹) * (b * second M + |pair J y x|) * bound J⁻¹) =
    k * ((u + δ⁻¹) * bound J⁻¹) * (b * second M + |pair J y x|)
  ring

end PMix.Wedge
