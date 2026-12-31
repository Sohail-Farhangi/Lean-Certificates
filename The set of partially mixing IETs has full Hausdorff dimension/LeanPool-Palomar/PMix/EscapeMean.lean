module

public import PMix.OverlapCover
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A uniform lower bound on mean separation forces escaping mass -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
namespace PMix

variable {X : Type*} [MeasurableSpace X]
  {m : Measure X} [IsFiniteMeasure m] {d : ℕ → X → ℝ}
  {γ D : ℝ} {U : Set X}

private theorem cap_setIntegral {f : X → ℝ} {r : ℝ}
    (hu : MeasurableSet U) (hf : IntegrableOn f U m)
    (hr : ∀ x ∈ U, f x ≤ r) :
    ∫ x in U, f x ∂m ≤ r * m.real U := by
  have h := setIntegral_mono_on hf
    (integrableOn_const (C := r) (measure_ne_top m U)) hu hr
  simpa only [setIntegral_const, smul_eq_mul, mul_comm] using h

theorem Escapes.of_mean (hγ : 0 < γ) (hD : 0 < D)
    (hu : MeasurableSet U) (hd : ∀ k, Measurable (d k))
    (hi : ∀ k, IntegrableOn (d k) U m) (hb : ∀ k, ∀ x ∈ U, d k x ≤ D)
    (hme : ∀ᶠ k in atTop, γ * m.real U ≤ ∫ x in U, d k x ∂m) :
    Escapes m d (γ / 2) ((γ / 2) / D) U := by
  filter_upwards [hme] with k hk
  let A := U ∩ {x | γ / 2 ≤ d k x}
  have ha : MeasurableSet A := hu.inter (measurableSet_le measurable_const (hd k))
  have hs : A ⊆ U := inter_subset_left
  have h₁ := cap_setIntegral ha ((hi k).mono_set hs) (fun x hx ↦ hb k x (hs hx))
  have h₂ : ∫ x in U \ A, d k x ∂m ≤ (γ / 2) * m.real U := by
    have hlow : ∀ x ∈ U \ A, d k x ≤ γ / 2 := fun x hx ↦
      (lt_of_not_ge fun h ↦ hx.2 ⟨hx.1,h⟩).le
    exact (cap_setIntegral (hu.diff ha) ((hi k).mono_set sdiff_subset) hlow).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset) (half_pos hγ).le)
  rw [setIntegral_sdiff ha (hi k) hs] at h₂
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  change γ / 2 * m.real U ≤ m.real A * D
  linarith only [h₁,h₂,hk]

end PMix
