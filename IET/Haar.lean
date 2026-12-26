module

public import Mixing.SpectralTypeDisjointness
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Complex.Circle

/-!
# Vanishing of the nonconstant Fourier coefficients of Haar measure

On the dual of the integers we can exhibit a character taking any fixed
nonzero integer to -1. Translation by that character leaves Haar measure
unchanged but changes the integrand by its value at this integer.
-/

@[expose] public section

open Filter MeasureTheory Mixing
open scoped Topology

namespace IET

/-- An explicit character separating any nonidentity element of ℤ from the identity. -/
theorem intDual_separates (g : Multiplicative ℤ) (hg : g ≠ 1) :
    ∃ ψ : DiscreteDual (Multiplicative ℤ), (dualEvaluation g ψ : ℂ) ≠ 1 := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  let _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  let a : ℝ := Real.pi / (g.toAdd : ℝ)
  let ψ : Multiplicative ℤ →* Circle :=
    { toFun := fun x => Circle.exp (a * (x.toAdd : ℝ))
      map_one' := by simp
      map_mul' := by
        intro x y
        change Circle.exp (a * ((x.toAdd + y.toAdd : ℤ) : ℝ)) = _
        rw [Int.cast_add, mul_add, Circle.exp_add] }
  refine ⟨⟨ψ, continuous_of_discreteTopology⟩, ?_⟩
  have hn : (g.toAdd : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (fun h => hg (Multiplicative.toAdd.injective h))
  change (Circle.exp (a * (g.toAdd : ℝ)) : ℂ) ≠ 1
  rw [show a * (g.toAdd : ℝ) = Real.pi from div_mul_cancel₀ _ hn]
  exact fun h => Circle.exp_pi_ne_one (Subtype.ext (h.trans Circle.coe_one.symm))

/-- Haar measure on the dual of ℤ has zero coefficients away from zero. -/
theorem haar_fourier_eq_zero (μ : Measure (DiscreteDual (Multiplicative ℤ)))
    [μ.IsMulLeftInvariant] (g : Multiplicative ℤ) (hg : g ≠ 1) :
    spectralFourier μ g = 0 := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  obtain ⟨ψ, hψ⟩ := intDual_separates g hg
  have he : (dualEvaluation g ψ : ℂ) * spectralFourier μ g = spectralFourier μ g := by
    unfold spectralFourier
    rw [← integral_const_mul]
    calc
      _ = ∫ χ, (dualEvaluation g (ψ * χ) : ℂ) ∂μ := by
        apply integral_congr_ae
        exact .of_forall fun χ => (Circle.coe_mul (ψ g) (χ g)).symm
      _ = _ := integral_mul_left_eq_self (fun χ => (dualEvaluation g χ : ℂ)) ψ
  by_contra hn
  exact hψ (mul_right_cancel₀ hn (he.trans (one_mul _).symm))

/-- In particular, a finite Haar measure is Rajchman. -/
theorem haar_rajchman (μ : Measure (DiscreteDual (Multiplicative ℤ))) [μ.IsMulLeftInvariant] :
    Tendsto (spectralFourier μ) cofinite (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cofinite_ne (1 : Multiplicative ℤ)] with g hg
  exact (haar_fourier_eq_zero μ g hg).symm

end IET
