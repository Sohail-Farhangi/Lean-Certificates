module

public import PMix.SignedTime
public import PMix.TowerMultiplier

/-! # The difference multiplier for a finite distribution of shifts -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion


open scoped ComplexConjugate Topology
open PMix.Sampling Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))


def ray (s : Finset ℤ) (c : ℤ → ℝ) (t : ℝ) : ℂ :=
  ∑ d ∈ s, (c d : ℂ) * phase (t*d)

def shiftWave (s : Finset ℤ) (c : ℤ → ℝ) (a : ℤ) (g : H) : H :=
  ∑ d ∈ s, (c d : ℂ) • U (signed (a+d)) (U (step 1) g - g)

def wavePoly (s : Finset ℤ) (c : ℤ → ℝ) (a : ℤ) : C(RepresentationSpectrum U,ℂ) :=
  (∑ d ∈ s, (c d : ℂ) • spectralCoefficient U (signed (a+d))) *
    (spectralCoefficient U (step 1) - 1)

theorem wave_calc (s : Finset ℤ) (c : ℤ → ℝ) (a : ℤ) (g : H) :
    spectralCalculus U (wavePoly U s c a) g = shiftWave U s c a g := by
  unfold wavePoly shiftWave
  rw [map_mul]
  change spectralCalculus U _ (spectralCalculus U (_-1) g) = _
  rw [map_sub,map_one,_root_.sub_apply,spectralCalculus_spectralCoefficient]
  simp only [map_sum,map_smul,spectralCalculus_spectralCoefficient,
    _root_.sum_apply,_root_.smul_apply]
  rfl

theorem ray_cont (s : Finset ℤ) (c : ℤ → ℝ) : Continuous (ray s c) := by
  unfold ray phase
  fun_prop

theorem wave_value (s : Finset ℤ) (c : ℤ → ℝ) (a : ℤ) (z : RepresentationSpectrum U) :
    wavePoly U s c a z = phase (-(turn U z * a)) * conj (ray s c (turn U z)) *
      conj (phase (turn U z)-1) := by
  simp only [wavePoly,ContinuousMap.mul_apply,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,ContinuousMap.one_apply,
    step_coeff,Nat.cast_one,mul_one,ray,map_sub,map_one,Sampling.phase_conj,map_sum,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [signed_coeff,Int.cast_add,mul_add,neg_add,phase_add,map_mul,
    Complex.conj_ofReal,Sampling.phase_conj]
  ring

end PMix.Motion
