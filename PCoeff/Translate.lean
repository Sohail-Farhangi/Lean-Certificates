module

public import PCoeff.Tubes

/-! # Normalization after translation along the narrow direction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {A : Space d →ₗ[ℝ] Space d} {S C b r : ℝ}


variable {a s : ℝ} {c z y p : Space d}

/-- A thickened input gives an output on a short tube of width O(S b)
in the raw linear coordinates. The lift uses y equal to minus the width. -/
theorem lift_near (hS : 0 < S) (hC : 0 < C) (hr : r ≤ b)
    (hop : ∀ x, ‖A x‖ ≤ C*S*‖x‖)
    (hc : ‖A c‖ ≤ C*S*b) (hy : A y = -(s • p))
    (ha : 1 ≤ a) (hz : ‖c + a • z + y‖ < 2*r) :
    ‖A z - (s/a) • p‖ ≤ 3*C*S*b := by
  have ha' := zero_lt_one.trans_le ha
  have he : a • (A z - (s/a) • p) = A (c + a • z + y) - A c := by
    rw [map_add,map_add,map_smul,hy,smul_sub,smul_smul,mul_div_cancel₀ _ ha'.ne']
    abel
  have h := (norm_sub_le (A (c+a • z+y)) (A c)).trans
    (add_le_add ((hop _).trans (mul_le_mul_of_nonneg_left
      (hz.le.trans (mul_le_mul_of_nonneg_left hr (by norm_num))) (mul_pos hC hS).le)) hc)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos ha'] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) ha).trans (h.trans_eq (by ring))

theorem scale_mem (hS : 0 < S) (hC : 0 < C) (ha : a ∈ Set.Icc (1:ℝ) 2)
    (hs : s ∈ Set.Icc (S/C) (C*S)) :
    s/a ∈ Set.Icc (S/(2*C)) (C*S) := by
  have ha' := zero_lt_one.trans_le ha.1
  have hs' := div_pos hS hC
  constructor
  · rw [show S/(2*C) = S/C/2 by ring]
    exact div_le_div₀ (hs'.le.trans hs.1) hs.1 ha' ha.2
  exact (div_le_self (hs'.le.trans hs.1) ha.1).trans hs.2

theorem scale_quot (hS : 0 < S) (hC : 0 < C) {u v : ℝ}
    (hu : u ∈ Set.Icc (S/(2*C)) (C*S)) (hv : v ∈ Set.Icc (S/(2*C)) (C*S)) :
    v/u ∈ Set.Icc (0:ℝ) (2*C^2) := by
  have hp : 0 < S/(2*C) := by positivity
  refine ⟨div_nonneg (hp.le.trans hv.1) (hp.le.trans hu.1),?_⟩
  refine (div_le_div₀ (mul_pos hC hS).le hv.2 hp hu.1).trans_eq ?_
  field_simp

end Radial

end PMix.Fixed
