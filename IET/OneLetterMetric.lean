module

public import IET.OneLetterMeasure
public import Mathlib.Tactic.Abel

/-! # Geometric common returns exclude every decorrelating vector -/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace IET.OneLetter

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [WeaklyLocallyCompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular]
  {T : X → X} {A : ℕ → Set X} {q : ℕ → ℕ}

/-- Uniformly small displacements on varying measurable sets give small
restricted errors for *every* square-integrable vector. -/
theorem restriction_error (hT : MeasurePreserving T μ μ)
    (hA : ∀ n, MeasurableSet (A n))
    (hret : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ x ∂μ, x ∈ A n → dist (T^[q n] x) x < δ)
    (f : Lp ℂ 2 μ) :
    Tendsto (fun n => cut μ (hA n) ((Lp.compMeasurePreservingₗᵢ ℂ T hT ^ (q n)) f - f))
      atTop (𝓝 0) := by
  let U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ T hT
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨g, hg₁, hg₂, hg₃, hg₄⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) (ENNReal.ofReal_ne_zero_iff.mpr hε')
  let v := hg₄.toLp g
  have hv : v =ᵐ[μ] g := hg₄.coeFn_toLp
  have hdiff : ‖f - v‖ ≤ ε / 4 := by
    have hd : ⇑(f - v) =ᵐ[μ] ⇑f - g :=
      (Lp.coeFn_sub f v).trans (EventuallyEq.rfl.sub hv)
    rw [Lp.norm_def, eLpNorm_congr_ae hd]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₂).trans_eq
      (ENNReal.toReal_ofReal hε'.le)
  let c : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  let η := (ε / 4) / (c + 1)
  have hη : 0 < η := by unfold η; positivity
  have hη' : c * η ≤ ε / 4 := by
    calc
      c * η ≤ (c + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = ε / 4 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨δ, hδ, hgu⟩ := Metric.uniformContinuous_iff.mp
    (hg₁.uniformContinuous_of_continuous hg₃) η hη
  filter_upwards [hret δ hδ] with n hn
  rw [dist_zero_right]
  let R := cut μ (hA n)
  let V := U ^ (q n)
  have hsmall : ‖R (V v - v)‖ ≤ ε / 4 := by
    apply le_trans _ hη'
    apply Lp.norm_le_of_ae_bound hη.le
    have hae : R (V v - v) =ᵐ[μ] (A n).indicator ⇑(V v - v) := cutFn_ae (hA n) _
    have hv' : V v =ᵐ[μ] g ∘ T^[q n] := (iterates_ae hT (q n) v).trans
      ((hT.iterate _).quasiMeasurePreserving.ae_eq_comp hv)
    filter_upwards [hae, Lp.coeFn_sub (V v) v, hv, hv', hn] with x hx hs h₁ h₂ h₃
    rw [hx]
    by_cases hxA : x ∈ A n
    · rw [indicator_of_mem hxA, hs, Pi.sub_apply, h₁, h₂, Function.comp_apply, ← dist_eq_norm]
      exact (hgu (h₃ hxA)).le
    · rw [indicator_of_notMem hxA, norm_zero]
      exact hη.le
  change ‖R (V f - f)‖ < ε
  have he : R (V f - f) = R (V v - v) + R (V (f-v) - (f-v)) := by
    rw [← map_add, map_sub V]
    congr 1
    abel
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  have hr : ‖R (V (f-v) - (f-v))‖ ≤ ‖V (f-v)‖ + ‖f-v‖ :=
    (norm_cutFn_le (hA n) _).trans (norm_sub_le _ _)
  rw [LinearIsometry.norm_map] at hr
  linarith

/-- Common returns of every fixed multiple on a positive-mass sequence
of sets preclude nonzero weakly stable vectors in an ergodic system.

The sets need not be almost invariant. The same sets and times must work
for all fixed multipliers, but no uniformity in the multiplier is needed. -/
theorem no_decay_of_common_returns (hT : Ergodic T μ)
    (hA : ∀ n, MeasurableSet (A n))
    (hpos : ¬ Tendsto (fun n => μ.real (A n)) atTop (𝓝 0))
    {h : ℕ → ℕ} (hh : Tendsto h atTop atTop)
    (hret : ∀ (i : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ x ∂μ, x ∈ A n → dist (T^[i * h n] x) x < δ)
    (f : Lp ℂ 2 μ)
    (hf : Tendsto (fun n : ℕ => ⟪f, (Lp.compMeasurePreservingₗᵢ ℂ T hT.toMeasurePreserving ^ n) f⟫_ℂ)
      atTop (𝓝 0)) : f = 0 :=
  ergodic_obstruction hT hA hpos hh
    (fun g i => restriction_error (q := fun n => i * h n) hT.toMeasurePreserving hA (hret i) g)
    f hf

end IET.OneLetter
end
