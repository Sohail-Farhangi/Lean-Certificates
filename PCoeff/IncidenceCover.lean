module

public import PCoeff.IncidenceAngles

/-! # Integrating the angular majorant over a subprobability -/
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


theorem close_cost [IsFiniteMeasure μ] (h : Density μ (D/a) (a^8))
    (ha : a ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D) (hR : 0 ≤ R) (hp : Cross f g M)
    {n : ℕ} (hn : n ≤ 8) :
    μ.real (closeSet R f g (a^n)) ≤ (D/a) * (doubleCost k R M * a^n * a^n) := by
  obtain ⟨v,hv,h₁⟩ := hp.main
  obtain ⟨w,hw,hz,h₂⟩ := hp.other
  exact h.two (div_nonneg hD ha.1.le) ⟨pow_pos ha.1 _,pow_le_one₀ ha.1.le ha.2⟩
    (power_le ha hn) (power_le ha hn) hR hp.left hp.right hv h₁ hw hz h₂

theorem cover_int [IsFiniteMeasure μ] (R a C : ℝ) (f g : Space k →L[ℝ] ℝ) :
    Integrable (cover R a C f g) μ := by
  exact (((integrable_const _).add ((integrable_const _).indicator (close_meas _ _ _ _))).add
    ((integrable_const _).indicator (close_meas _ _ _ _))).add
      ((integrable_const _).indicator (close_meas _ _ _ _))

theorem cover_eval [IsFiniteMeasure μ] (R a C : ℝ) (f g : Space k →L[ℝ] ℝ) :
    ∫ z, cover R a C f g z ∂μ =
      μ.real univ * (C*a^4) + μ.real (closeSet R f g (a^2)) * C +
      μ.real (closeSet R f g (a^4)) * (C/a^4) + μ.real (closeSet R f g (a^6)) * (C/a^8) := by
  have h (s t : ℝ) : Integrable ((closeSet R f g s).indicator (fun _ ↦ t)) μ :=
    (integrable_const _).indicator (close_meas _ _ _ _)
  have h₁ : Integrable (fun z ↦ C*a^4 + (closeSet R f g (a^2)).indicator (fun _ ↦ C) z) μ :=
    (integrable_const _).add (h _ _)
  have h₂ : Integrable (fun z ↦ C*a^4 + (closeSet R f g (a^2)).indicator (fun _ ↦ C) z +
      (closeSet R f g (a^4)).indicator (fun _ ↦ C/a^4) z) μ := h₁.add (h _ _)
  unfold cover
  rw [integral_add h₂ (h _ _),integral_add h₁ (h _ _),integral_add (integrable_const _) (h _ _)]
  simp only [integral_const,integral_indicator_const _ (close_meas _ _ _ _),smul_eq_mul]

end Incidence

end PMix.Fixed
