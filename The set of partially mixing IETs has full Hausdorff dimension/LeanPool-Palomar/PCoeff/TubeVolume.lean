module

public import PCoeff.Slab

/-! # Volume of the inverse image of a thin segment -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {A : Space d →ₗ[ℝ] Space d} {S C b r : ℝ}


variable {L U J : ℝ}

/-- The full-dimensional volume of a tube at radius S b and length O(S). -/
def tubeCost (d : ℕ) (L U J : ℝ) := (L+1)*(2*(U+J))^d

theorem tube_calc (hd : 1 ≤ d) (hb : b ∈ Set.Ioc (0:ℝ) 1) (hs : 0 < S)
    (hU : 0 ≤ U) (hJ : 0 ≤ J) :
    (L/b + 1) * (2*(U*S*b + b*(J*S)))^d ≤
      tubeCost d L U J * S^d * b^(d-1) := by
  have h := hb.1
  have h' : L/b + 1 ≤ (L+1)/b := by
    rw [add_div]; exact add_le_add le_rfl ((one_le_div h).mpr hb.2)
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (2*(U*S*b + b*(J*S)))^d)).trans_eq ?_
  rw [show 2*(U*S*b+b*(J*S)) = 2*(U+J)*S*b by ring,mul_pow,mul_pow]
  unfold tubeCost
  apply (mul_right_cancel₀ hb.1.ne')
  rw [mul_assoc _ (b^(d-1)),← pow_succ,Nat.sub_add_cancel hd]
  field_simp

theorem tube_cover (hd : 1 ≤ d) (hb : b ∈ Set.Ioc (0:ℝ) 1) (hs : 0 < S)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hJ : 0 ≤ J)
    (ha : MeasurePreserving A volume volume) (z : Space d) (hz : ‖A z‖ ≤ J*S) :
    ∃ E : Set (Space d), MeasurableSet E ∧ volume E ≠ ⊤ ∧
      volume.real E ≤ tubeCost d L U J * S^d * b^(d-1) ∧
      ∀ y p, p ∈ Set.Icc (0:ℝ) L → ‖A y-p • A z‖ ≤ U*S*b → y ∈ E := by
  let W := slab (A z) b L (U*S*b+b*(J*S))
  have hm : MeasurableSet W := slab_meas _ _ _ _
  have hp := hb.1
  have hc := mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hL zero_le_one)
    (pow_nonneg (by positivity : 0 ≤ 2*(U+J)) d)) (pow_pos hs d).le) (pow_pos hp (d-1)).le
  have h : volume W ≤ ENNReal.ofReal (tubeCost d L U J * S^d * b^(d-1)) :=
    (slab_volume _ (by positivity) hL hp).trans
      (ENNReal.ofReal_le_ofReal (tube_calc hd hb hs hU hJ))
  refine ⟨A ⁻¹' W,hm.preimage ha.measurable,?_,?_,fun _ _ h₁ h₂ ↦ slab_mem hp h₁ hz h₂⟩
  · rw [ha.measure_preimage hm.nullMeasurableSet]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  rw [measureReal_def,ha.measure_preimage hm.nullMeasurableSet]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hc)

end Radial

end PMix.Fixed
