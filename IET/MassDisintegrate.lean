module

public import IET.MassControlExist
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-! # Disintegrating a total-space weak limit

Take conditional measures with respect to the marginal of a full
positive control measure. We may enlarge the control measure by the
reference product measure at the outset. Then every conull set for the
control marginal is also conull for the reference marginal.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BoundedContinuousFunction

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X]
  {η : Measure Z} {m : Measure X} {ρ : Measure (Z × X)}
  [IsFiniteMeasure η] [IsProbabilityMeasure m] [IsFiniteMeasure ρ]

omit [StandardBorelSpace X] [Nonempty X] [IsFiniteMeasure η] [IsFiniteMeasure ρ] in
theorem base_dominated (h : η.prod m ≤ ρ) : η ≪ ρ.fst := by
  have hm := Measure.fst_mono h
  rw [Measure.fst_prod] at hm
  exact Measure.absolutelyContinuous_of_le hm

/-- The total-space Radon-Nikodym derivative is, in almost every
fibre, the conditional derivative times a scalar depending on the base. -/
theorem disintegrate_rn (ρ : Measure (Z × X)) [IsFiniteMeasure ρ] :
    ∀ᵐ z ∂η, ∀ᵐ x ∂m, ρ.rnDeriv (η.prod m) (z, x) =
      ρ.fst.rnDeriv η z * (ρ.condKernel z).rnDeriv m x := by
  have h := rnDeriv_measure_compProd ρ.fst η ρ.condKernel (Kernel.const Z m)
  rw [ρ.disintegrate ρ.condKernel, Measure.compProd_const] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with z hz
  have he := Kernel.rnDeriv_eq_rnDeriv_measure (κ := ρ.condKernel)
    (η := Kernel.const Z m) (a := z)
  simp only [Kernel.const_apply] at he
  filter_upwards [hz, he] with x hx he'
  exact hx.trans (congrArg (_ * ·) he')

variable [TopologicalSpace Z] [TopologicalSpace X] [BorelSpace Z]
  [BorelSpace (Z × X)] [TopologicalSpace.MetrizableSpace Z]
  {l : Filter ℕ} [l.NeBot] {g : ℕ → Z × X → ℂ} {k : Z × X → ℂ}

/-- A bounded continuous fibre test ψ whose moments vanish after
multiplication by a base cutoff w retains this property almost
everywhere for the disintegrated weak limit. -/
theorem Control.test_fibre_zero (hc : Control (η.prod m) l g ρ k) (ψ : X →ᵇ ℂ) (w : Z →ᵇ ℂ)
    (hz : ∀ n, ∀ᵐ z ∂η, w z * (∫ x, ψ x * g n (z, x) ∂m) = 0) :
    ∀ᵐ z ∂ρ.fst, w z * (∫ x, ψ x * k (z, x) ∂ρ.condKernel z) = 0 := by
  let W : Z × X →ᵇ ℂ := w.compContinuous ⟨Prod.fst, continuous_fst⟩
  let P : Z × X →ᵇ ℂ := ψ.compContinuous ⟨Prod.snd, continuous_snd⟩
  have hi : Integrable (fun z => w z * (∫ x, ψ x * k (z, x) ∂ρ.condKernel z)) ρ.fst :=
    integrable_mul_test (integrable_mul_test hc.density P).integral_condKernel w
  apply ae_zero_of_singular_bound (ρ := 0) hi Measure.MutuallySingular.zero_left
  intro φ
  let Φ : Z × X →ᵇ ℂ := φ.compContinuous ⟨Prod.fst, continuous_fst⟩ * (W * P)
  have he (ν : Measure X) (z : Z) (f : Z × X → ℂ) :
      (∫ x, Φ (z, x) * f (z, x) ∂ν) = φ z * (w z * ∫ x, ψ x * f (z, x) ∂ν) := by
    change (∫ x, φ z * (w z * ψ x) * f (z, x) ∂ν) = _
    simp only [mul_assoc, integral_const_mul]
  have ht := hc.tendsto Φ
  have hz' (n : ℕ) : (∫ p, Φ p * g n p ∂η.prod m) = 0 := by
    rw [integral_prod _ (integrable_mul_test (hc.term n) Φ)]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hz n] with z h
    rw [he, h, mul_zero]
  simp only [hz'] at ht
  have hh := tendsto_nhds_unique ht tendsto_const_nhds
  rw [← Measure.integral_condKernel (integrable_mul_test hc.density Φ)] at hh
  simp_rw [he] at hh
  simp [hh]

end IET.Mass
end
