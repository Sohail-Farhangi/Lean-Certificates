module

public import PCoeff.IncidenceAxes

/-! # Separating four angular ranges at a given scale -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}


def closeSet (R : ℝ) (f g : Space k →L[ℝ] ℝ) (s : ℝ) := box R f s ∩ band g s

theorem close_meas (R : ℝ) (f g : Space k →L[ℝ] ℝ) (s : ℝ) :
    MeasurableSet (closeSet R f g s) :=
  (box_meas _ _ _).inter (meas_band _ _)

theorem Axes.far (h : Axes B x M f g) (hR : 0 ≤ R)
    (hr : 0 < r) (hd : r ≤ d) (hz : z ∈ closedBall 0 R)
    (he : z ∉ closeSet R f g d) (hC : gain k R M ≤ C) :
    |correlation R r (B x) (B z)| ≤ C * r / d^2 := by
  obtain ⟨w,hw,h₁,h₂⟩ := h.separate (hr.trans_le hd) (z := z)
    (fun h ↦ he ⟨⟨hz,h.1⟩,h.2⟩)
  obtain ⟨v,hv,hm⟩ := h.main
  rw [le_div_iff₀ (pow_pos (hr.trans_le hd) 2),mul_comm]
  exact (correlation_gain hr hd hR hv hm hw h₁ h₂).trans
    (mul_le_mul_of_nonneg_right hC hr.le)

def cover (R a C : ℝ) (f g : Space k →L[ℝ] ℝ) (z : Space k) :=
  C * a^4 + (closeSet R f g (a^2)).indicator (fun _ ↦ C) z +
    (closeSet R f g (a^4)).indicator (fun _ ↦ C/a^4) z +
    (closeSet R f g (a^6)).indicator (fun _ ↦ C/a^8) z

theorem Axes.bound (h : Axes B x M f g) (hR : 0 ≤ R)
    (ha : a ∈ Ioc (0:ℝ) 1) (hz : z ∈ closedBall 0 R)
    (hc : 0 ≤ C) (h₁ : gain k R M ≤ C) (h₂ : crude k R M ≤ C) :
    |correlation R (a^8) (B x) (B z)| ≤ cover R a C f g z := by
  have hp := ha.1
  have hp' := pow_pos hp 8
  have h₀ : 0 ≤ C * a^4 := by positivity
  have hN (s t : ℝ) (ht : 0 ≤ t) :
      0 ≤ (closeSet R f g s).indicator (fun _ ↦ t) z := indicator_nonneg (fun _ _ ↦ ht) z
  have u := hN (a^2) C hc
  have v := hN (a^4) (C/a^4) (by positivity)
  have w := hN (a^6) (C/a^8) (by positivity)
  unfold cover
  by_cases he : z ∈ closeSet R f g (a^6)
  · rw [indicator_of_mem he]
    obtain ⟨_,hv,hM⟩ := h.main
    exact ((correlation_crude hp' hR hv hM _).trans
      (div_le_div_of_nonneg_right h₂ hp'.le)).trans
      (le_add_of_nonneg_left (add_nonneg (add_nonneg h₀ u) v))
  apply le_add_of_le_of_nonneg _ w
  by_cases hf : z ∈ closeSet R f g (a^4)
  · rw [indicator_of_mem hf]
    apply le_add_of_nonneg_of_le (add_nonneg h₀ u)
    exact (h.far hR hp' (power_le ha (by decide)) hz he h₁).trans_eq (by field_simp)
  apply le_add_of_le_of_nonneg _ v
  by_cases hg : z ∈ closeSet R f g (a^2)
  · rw [indicator_of_mem hg]
    apply le_add_of_nonneg_of_le h₀
    exact (h.far hR hp' (power_le ha (by decide)) hz hf h₁).trans_eq (by field_simp)
  apply le_add_of_le_of_nonneg _ u
  exact (h.far hR hp' (power_le ha (by decide)) hz hg h₁).trans_eq (by field_simp)

end Incidence

end PMix.Fixed
