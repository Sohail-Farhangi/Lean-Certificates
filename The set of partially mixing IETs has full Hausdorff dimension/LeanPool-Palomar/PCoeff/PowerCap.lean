module

public import PCoeff.CutScale

/-! # The distribution of the kth power of the radius -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}


def power (x : Space k) := (L x)^k

theorem power_meas : Measurable (power L) :=
  L.continuous_of_finiteDimensional.measurable.pow_const k

theorem cap_eq (hk : k ≠ 0) (S : Set (Space k)) (hR : 0 < R) :
    power L ⁻¹' Set.Iic (R^k) ∩ cut L S B = cut L S (min R B) := by
  ext x
  change ((L x)^k ≤ R^k ∧ dir L x ∈ S ∧ 0 < L x ∧ L x ≤ B) ↔
      (dir L x ∈ S ∧ 0 < L x ∧ L x ≤ min R B)
  constructor
  · rintro ⟨h,hx,hp,hl⟩
    exact ⟨hx,hp,le_min ((pow_le_pow_iff_left₀ hp.le hR.le hk).mp h) hl⟩
  rintro ⟨hx,hp,hl⟩
  exact ⟨pow_le_pow_left₀ hp.le (hl.trans (min_le_left _ _)) _,hx,hp,hl.trans (min_le_right _ _)⟩

theorem cap_vol (S : Set (Space k)) (hB : 0 < B) (q : ℝ) (hk : k ≠ 0) :
    volume (power L ⁻¹' Set.Iic q ∩ cut L S B) =
      volume (cut L S 1) * ENNReal.ofReal (min q (B^k)) := by
  rcases le_or_gt q 0 with hq|hq
  · have he : power L ⁻¹' Set.Iic q ∩ cut L S B = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun x hx ↦ (pow_pos hx.2.2.1 k).not_ge (le_trans hx.1 hq)
    rw [he,measure_empty,ENNReal.ofReal_of_nonpos ((min_le_left _ _).trans hq),mul_zero]
  let R := q ^ ((k:ℝ)⁻¹)
  have hR : 0 < R := Real.rpow_pos_of_pos hq _
  have h : R^k = q := Real.rpow_inv_natCast_pow hq.le hk
  rw [← h,cap_eq L hk S hR,cut_volume L S (lt_min hR hB),mul_comm]
  rcases le_total R B with h'|h'
  · rw [min_eq_left h',min_eq_left (pow_le_pow_left₀ hR.le h' k)]
  rw [min_eq_right h',min_eq_right (pow_le_pow_left₀ hB.le h' k)]

end Sector
end PMix.Fixed
