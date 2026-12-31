module

public import PCoeff.FlagInterior
public import PCoeff.FlagNorm

/-! # A single test neighbourhood for linear operators bounded on the cone -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


open Metric

theorem Standard.neighbourhood (h : Standard p) :
    ∃ y : Fin k → ℝ, ∃ a : ℝ, 0 < a ∧ y ∈ cone p ∧
      ∀ u : Fin k → ℝ, ‖u‖ ≤ 1 →
        y+a • u ∈ cone p ∧ total p (y+a • u) ≤ total p y + 1 := by
  obtain ⟨y,hy⟩ := h.interior_point
  have hu : {x | total p x < total p y + 1} ∈ 𝓝 y :=
    (total p).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨a,ha,he⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (mem_interior_iff_mem_nhds.mp hy) hu)
  refine ⟨y,a/2,by positivity,interior_subset hy,fun u h ↦ ?_⟩
  have hx : y + (a/2) • u ∈ ball y a := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) h).trans_lt (by linarith)
  exact ⟨(he hx).1,le_of_lt (he hx).2⟩

theorem linear_from_unit {T : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)} {R : ℝ}
    (h : ∀ x, ‖x‖ ≤ 1 → ‖T x‖ ≤ R) (x : Fin k → ℝ) : ‖T x‖ ≤ R*‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  have hh := h (‖x‖⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx'),inv_mul_cancel₀ hx'.ne'])
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx'),
    inv_mul_le_iff₀ hx',mul_comm] at hh
  exact hh

theorem Standard.operator (h : Standard p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (R : ℝ), 0 ≤ R →
      (∀ y ∈ cone p, ‖T y‖ ≤ R * total p y) → ∀ x, ‖T x‖ ≤ C*R*‖x‖ := by
  obtain ⟨y,a,ha,hy,hv⟩ := h.neighbourhood
  have hn := total_nn hy
  refine ⟨(2*total p y+1)/a,by positivity,fun T R hR hT ↦ linear_from_unit ?_⟩
  intro u hu
  obtain ⟨hu₁,hu₂⟩ := hv u hu
  have hh := (norm_sub_le _ _).trans (add_le_add
    ((hT _ hu₁).trans (mul_le_mul_of_nonneg_left hu₂ hR)) (hT _ hy))
  rw [map_add,add_sub_cancel_left,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀' ha]
  linarith only [hh]

end Suspend

end PMix.Fixed
