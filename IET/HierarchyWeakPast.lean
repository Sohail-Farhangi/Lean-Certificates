module

public import IET.HierarchyPast
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# The strip for a weak limit over a base

The matrix measures in the backward construction need not converge at
each state. This version uses only convergence against base indicators
times characters. In particular, there is no pointwise subsequence
assumption in the state coordinate.
-/

@[expose] public section
noncomputable section

namespace IET.Hierarchy

open IET.Boundary Filter MeasureTheory
open scoped Topology

variable {Γ κ Z : Type*} [AddCommGroup Γ] [Countable Γ] [Countable κ]
  [MeasurableSpace Z] {ρ : Measure Z}

/-- Localize the base tests to the measurable region where the corresponding
clock value exceeds H. On that region the weak limit vanishes a.e. -/
theorem weak_strip (r : Z → Γ →+ ℝ) (hr : ∀ t, Measurable fun z => r z t)
    (H : ℝ) (B : ℕ → Z → Γ → Matrix κ κ ℂ)
    (hB : ∀ n, ∀ᵐ z ∂ρ, ∀ t k l, B n z t k l ≠ 0 → |r z t| ≤ H)
    (j : Z → Γ → Matrix κ κ ℂ)
    (hi : ∀ t k l, Integrable (fun z => j z t k l) ρ)
    (hj : ∀ t k l s, MeasurableSet s →
      Tendsto (fun n => ∫ z in s, B n z t k l ∂ρ) atTop (𝓝 (∫ z in s, j z t k l ∂ρ))) :
    ∀ᵐ z ∂ρ, ∀ t, j z t ≠ 0 → |r z t| ≤ H := by
  have he : ∀ᵐ z ∂ρ, ∀ t k l, H < |r z t| → j z t k l = 0 := by
    simp only [ae_all_iff]
    intro t k l
    let E := {z | H < |r z t|}
    have hE : MeasurableSet E := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hr t))
    apply (ae_restrict_iff' hE).mp
    apply ((hi t k l).mono_measure Measure.restrict_le_self).ae_eq_zero_of_forall_setIntegral_eq_zero
    intro s hs _
    rw [Measure.restrict_restrict hs]
    apply tendsto_nhds_unique (hj t k l (s ∩ E) (hs.inter hE))
    have hz (n : ℕ) : (∫ z in s ∩ E, B n z t k l ∂ρ) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      apply (ae_restrict_iff' (hs.inter hE)).mpr
      filter_upwards [hB n] with z h hz
      by_contra hn
      exact not_lt.mpr (h t k l hn) hz.2
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop (α := ℕ)))
  filter_upwards [he] with z hz t ht
  exact le_of_not_gt fun h => ht (Matrix.ext fun k l => hz t k l h)

/-- Apply the weak-limit strip estimate to arbitrary finite weighted
averages of earlier word products transported to the terminal clock. -/
theorem weak_strip_of_past {β Δ ι : Type*} [AddCommGroup Δ] [Fintype ι] [DecidableEq ι]
    (r : Z → Γ →+ ℝ) (hr : ∀ t, Measurable fun z => r z t) (H : ℝ)
    (S : ∀ z, β → Source Δ ι κ (r z) H) (s : ℕ → Finset β) (w : ℕ → β → ℂ)
    (j : Z → Γ → Matrix κ κ ℂ)
    (hi : ∀ t k l, Integrable (fun z => j z t k l) ρ)
    (hj : ∀ t k l E, MeasurableSet E →
      Tendsto (fun n => ∫ z in E, ∑ a ∈ s n, w n a * (S z a).array t k l ∂ρ)
        atTop (𝓝 (∫ z in E, j z t k l ∂ρ))) :
    ∀ᵐ z ∂ρ, ∀ t, j z t ≠ 0 → |r z t| ≤ H := by
  refine weak_strip r hr H
    (fun n z t => Matrix.of fun k l => ∑ a ∈ s n, w n a * (S z a).array t k l)
    ?_ j hi hj
  intro n
  apply Eventually.of_forall
  intro z t k l h
  simp only [Matrix.of_apply] at h
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (S z a).strip t k l (right_ne_zero_of_mul ha)

end IET.Hierarchy

end
