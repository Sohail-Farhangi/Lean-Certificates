module

public import PCoeff.IncidenceGain
public import PCoeff.IncidencePowers

/-! # A quantitative three-direction hypothesis for a bilinear form -/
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


abbrev Kernel (k : ℕ) := Space k →L[ℝ] Space k →L[ℝ] ℝ

structure Cross (f g : Space k →L[ℝ] ℝ) (M : ℝ) : Prop where
  left : ‖f‖ ≤ M
  right : ‖g‖ ≤ M
  main : ∃ v, f v = 1 ∧ ‖v‖ ≤ M
  other : ∃ w, g w = 1 ∧ f w = 0 ∧ ‖w‖ ≤ M

structure Axes (B : Kernel k) (x : Space k) (M : ℝ)
    (f g : Space k →L[ℝ] ℝ) : Prop where
  main : ∃ v, B x v = 1 ∧ ‖v‖ ≤ M
  left : ∃ v, B x v = 0 ∧ ‖v‖ ≤ M ∧ ∀ z, B z v = f z
  right : ∃ w, B x w = 0 ∧ ‖w‖ ≤ M ∧ ∀ z, B z w = g z
  cross : Cross f g M

def Active (B : Kernel k) (X : Set (Space k)) (M : ℝ) :=
  ‖B‖ ≤ M ∧ ∀ x ∈ X, ∃ f g, Axes B x M f g

variable {B : Kernel k}

theorem Axes.separate (h : Axes B x M f g) (hd : 0 < d)
    (he : z ∉ band f d ∩ band g d) :
    ∃ w, B z w = 1 ∧ B x w = 0 ∧ d * ‖w‖ ≤ M := by
  have ha : ∃ v, B x v = 0 ∧ ‖v‖ ≤ M ∧ d < |B z v| := by
    by_cases ht : |f z| ≤ d
    · obtain ⟨v,hv,hm,hc⟩ := h.right
      exact ⟨v,hv,hm,by rw [hc]; exact lt_of_not_ge (fun hg ↦ he ⟨ht,hg⟩)⟩
    obtain ⟨v,hv,hm,hc⟩ := h.left
    exact ⟨v,hv,hm,by rw [hc]; exact lt_of_not_ge ht⟩
  obtain ⟨v,hv,hm,hc⟩ := ha
  have hp := hd.trans hc
  refine ⟨(B z v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (abs_pos.mp hp)],
    by rw [map_smul,hv,smul_zero],?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_inv,← mul_assoc]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_inv_le_iff₀ hp).mpr
    (by rw [one_mul]; exact hc.le))).trans hm

end Incidence

end PMix.Fixed
