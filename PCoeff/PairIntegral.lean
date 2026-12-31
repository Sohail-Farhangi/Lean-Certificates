module

public import PCoeff.SmallSlope

/-! # Averaging two differences over the displacement variables -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
include hr hs hsr


def paired (r s R t : ℝ) (a : Space d) :=
  ∫ z, cone R z * ∫ x, detail r s x * detail r s (x+a+t • z)

omit hr hs hsr in
theorem compact_Fubini {f : Space d → Space d → ℝ}
    (hc : Continuous (Function.uncurry f)) (R S : ℝ)
    (h : ∀ z x, f z x ≠ 0 → ‖z‖ ≤ R ∧ ‖x‖ ≤ S) :
    Integrable (Function.uncurry f) (volume.prod volume) := by
  apply hc.integrable_of_hasCompactSupport
  refine bounded_support (max R S) ?_
  rintro ⟨z,x⟩ hx
  by_contra he
  obtain ⟨hz,hx'⟩ := h z x he
  exact hx.not_ge (max_le_max hz hx')

theorem paired_int (R t : ℝ) (a : Space d) :
    Integrable (Function.uncurry
      (fun z x ↦ detail r s x * (cone R z * detail r s (x+a+t • z))))
      (volume.prod volume) := by
  refine compact_Fubini ?_ R r ?_
  · simp only [detail,bump,cone]
    fun_prop
  intro z x h
  constructor
  · exact le_of_not_gt fun hz ↦ h (by rw [cone_zero hz.le,zero_mul,mul_zero])
  exact le_of_not_gt fun hx ↦ h (by rw [detail_zero hr hs hsr hx.le,zero_mul])

theorem paired_swap (R t : ℝ) (a : Space d) :
    paired r s R t a =
      ∫ x, detail r s x * ∫ z, cone R z * detail r s (x+a+t • z) := by
  have h := integral_integral_swap (paired_int hr hs hsr R t a)
  simp only [integral_const_mul] at h
  rw [← h]
  unfold paired
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

end Radial

end PMix.Fixed
