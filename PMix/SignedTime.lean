module

public import PMix.Turn
public import PMix.DFT

/-! # Signed pullbacks and their character in turns -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion


open scoped ComplexConjugate Topology
open PMix.Sampling Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))


def signed (a : ℤ) : IET.Time := Multiplicative.ofAdd a

theorem signed_add (a b : ℤ) : signed (a+b) = signed a * signed b := ofAdd_add _ _

theorem signed_mul (d : ℤ) (a b : ℕ) (h : d + a = b) :
    signed d * step a = step b := by
  change signed d * signed _ = signed _
  rw [← signed_add,h]

theorem coeff_mul (z : RepresentationSpectrum U) (a b : IET.Time) :
    spectralCoefficient U (a*b) z = spectralCoefficient U a z * spectralCoefficient U b z := by
  rw [spectralCoefficient_apply,spectralCoefficient_apply,spectralCoefficient_apply,
    map_mul,Circle.coe_mul]

theorem signed_coeff (z : RepresentationSpectrum U) (d : ℤ) :
    spectralCoefficient U (signed d) z = phase (-(turn U z*d)) := by
  have h : signed d * up d.toNat = up (-d).toNat := by
    change Multiplicative.ofAdd (d + -(d.toNat : ℤ)) =
      Multiplicative.ofAdd (-((-d).toNat : ℤ))
    congr 1
    omega
  apply mul_right_cancel₀ (show phase (turn U z * d.toNat) ≠ 0 from
    norm_ne_zero_iff.mp (by simp))
  have he : (d : ℝ) = (d.toNat : ℝ) - ((-d).toNat : ℝ) := by
    exact_mod_cast (show d = (d.toNat : ℤ) - ((-d).toNat : ℤ) by omega)
  rw [← phase_add,← turn_time U z d.toNat,← coeff_mul,h,turn_time]
  congr 1
  rw [he]
  ring

theorem step_coeff (z : RepresentationSpectrum U) (j : ℕ) :
    spectralCoefficient U (step j) z = phase (-(turn U z*j)) := by
  simpa only [step,signed,Int.cast_natCast] using signed_coeff U z j

end PMix.Motion
