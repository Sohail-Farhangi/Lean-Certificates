module

public import IET.MassDisintegrate
public import IET.HierarchyStrip

/-! # The strip for a disintegrated backward weak limit

A continuous clock permits testing with the multiplier
max(0, |r(z,v)| - H). Thus a full weak limit has the prescribed
strip in almost every conditional measure. The fibre strip theorem
and the product Radon-Nikodym formula then transfer it to the
absolutely continuous matrix density.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {Z Γ : Type*} [AddCommGroup Γ] [Countable Γ]

local instance : Countable (Multiplicative Γ) := Multiplicative.ofAdd.surjective.countable

local instance : StandardBorelSpace (Phase Γ) := by
  let _ : MetricSpace (Phase Γ) := TopologicalSpace.metrizableSpaceMetric _
  infer_instance

variable [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
  [TopologicalSpace.MetrizableSpace Z] [CompactSpace Z]
  {η : Measure Z} {m : Measure (Phase Γ)} {ρ : Measure (Z × Phase Γ)}
  [IsFiniteMeasure η] [IsProbabilityMeasure m] [IsFiniteMeasure ρ]
  {l : Filter ℕ} [l.NeBot] {g : ℕ → Z × Phase Γ → ℂ} {k : Z × Phase Γ → ℂ}

theorem Control.conditional_strip (hc : Control (η.prod m) l g ρ k)
    (r : Z → Γ →+ ℝ) (hr : ∀ v, Continuous (fun z => r z v)) (H : ℝ)
    (hs : ∀ n, ∀ᵐ z ∂η, ∀ v, H < |r z v| →
      coefficient m (fun χ => g n (z, χ)) v = 0) :
    ∀ᵐ z ∂ρ.fst, ∀ v, H < |r z v| →
      coefficient (ρ.condKernel z) (fun χ => k (z, χ)) v = 0 := by
  apply ae_all_iff.mpr
  intro v
  let w : Z →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => ((max 0 (|r z v| - H) : ℝ) : ℂ), by fun_prop⟩
  let ψ : Phase Γ →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact (wave (-v))
  have hz (n : ℕ) : ∀ᵐ z ∂η, w z * (∫ x, ψ x * g n (z, x) ∂m) = 0 := by
    filter_upwards [hs n] with z h
    by_cases hv : H < |r z v|
    · apply mul_eq_zero_of_right
      simpa only [ψ, BoundedContinuousFunction.mkOfCompact_apply, coefficient, mul_comm (g n _)] using h v hv
    · have hw : w z = 0 := by
        change ((max 0 (|r z v| - H) : ℝ) : ℂ) = 0
        rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hv)), Complex.ofReal_zero]
      rw [hw, zero_mul]
  filter_upwards [hc.test_fibre_zero ψ w hz] with z hz' hv
  have hw : w z ≠ 0 := by
    change ((max 0 (|r z v| - H) : ℝ) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (lt_max_of_lt_right (sub_pos.mpr hv)).ne'
  have he := (mul_eq_zero.mp hz').resolve_left hw
  simpa only [ψ, BoundedContinuousFunction.mkOfCompact_apply, coefficient, mul_comm (k _)] using he

theorem Control.density_strip [m.IsMulLeftInvariant] (hc : Control (η.prod m) l g ρ k)
    (hd : η.prod m ≤ ρ) (r : Z → Γ →+ ℝ) (hr : ∀ v, Continuous (fun z => r z v))
    {H : ℝ} (hH : 0 ≤ H) (hs : ∀ n, ∀ᵐ z ∂η, ∀ v, H < |r z v| →
      coefficient m (fun χ => g n (z, χ)) v = 0) :
    ∀ᵐ z ∂η, ∀ v, H < |r z v| →
      coefficient m (fun χ => acPart ρ (η.prod m) k (z, χ)) v = 0 := by
  have hη := base_dominated hd
  filter_upwards [hη.ae_le hc.density.condKernel_ae,
    hη.ae_le (hc.conditional_strip r hr H hs), disintegrate_rn (η := η) (m := m) ρ]
    with z hi hstrip hd' v hv
  have h := Hierarchy.density_strip (ν := m) (r z) hH hi hstrip v hv
  have he : coefficient m (fun χ => acPart ρ (η.prod m) k (z, χ)) v =
      (ρ.fst.rnDeriv η z).toReal • coefficient m
        (Hierarchy.density (ρ.condKernel z) m (fun χ => k (z, χ))) v := by
    unfold coefficient
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [hd'] with χ hχ
    rw [acPart, hχ, ENNReal.toReal_mul, mul_smul, Hierarchy.density, smul_mul_assoc]
  rw [he, h, smul_zero]

end IET.Mass
end
