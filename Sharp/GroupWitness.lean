module

public import Sharp.Observable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Dynamical vdC witnesses and comparison with the general mean bound -/

@[expose] public section

noncomputable section
open Real MeasureTheory

namespace Sharp

open scoped ComplexConjugate ENNReal

variable {G : Type} [AddGroup G] {R : Set G} {s t : ℝ}

/-- Appendix B, dynamical formulation with bounded complex observables. -/
def GroupVdC (R : Set G) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : Action G μ)
    (f : X → ℂ), MemLp f ∞ μ →
    (∀ r ∈ R, (∫ x, f (S.T r x) * conj (f x) ∂μ) = 0) → (∫ x, f x ∂μ) = 0

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Action G μ} {f : X → ℝ}

structure RealWitness (R : Set G) (s : ℝ) (S : Action G μ) (f : X → ℝ) : Prop where
  bounded : MemLp f ∞ μ
  L2 : MemLp f 2 μ
  unit : (∫ x, f x ^ 2 ∂μ) = 1
  mean : (∫ x, f x ∂μ) = √(beta s)
  pos : 0 < (∫ x, f x ∂μ)
  vanish : ∀ r ∈ R, (∫ x, f (S.T r x) * f x ∂μ) = 0

theorem RealWitness.norm (hw : RealWitness R s S f) : eLpNorm f 2 μ = 1 := by
  rw [hw.L2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs,hw.unit]

theorem real_as_complex (S : Action G μ) (f : X → ℝ) (r : G) :
    (∫ x, (f (S.T r x) : ℂ) * conj (f x : ℂ) ∂μ) =
      Complex.ofReal (∫ x, f (S.T r x) * f x ∂μ) := by
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul,integral_complex_ofReal]

theorem RealWitness.not_vdc {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {A : Action G ν} {v : Y → ℝ}
    (hw : RealWitness R s A v) : ¬ GroupVdC R := by
  intro h
  have he := h ν A (fun x => (v x:ℂ)) hw.bounded.ofReal
    (fun r hr => by rw [real_as_complex,hw.vanish r hr, Complex.ofReal_zero])
  rw [integral_complex_ofReal,Complex.ofReal_eq_zero] at he
  exact hw.pos.ne' he

variable [IsProbabilityMeasure μ] [Countable G]

theorem real_observable_optimal (hs : 2 < s) (hn : GroupNice R s) (S : Action G μ)
    (hf : MemLp f 2 μ) (h1 : (∫ x, f x^2 ∂μ) = 1)
    (hz : ∀ r ∈ R, (∫ x, f (S.T r x) * f x ∂μ) = 0) :
    |∫ x, f x ∂μ| ≤ √(beta s) := by
  have h := observable_optimal hs hn S (f := fun x => (f x:ℂ)) hf.ofReal
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using h1)
    (fun r hr => by rw [real_as_complex,hz r hr,Complex.ofReal_zero])
  rwa [integral_complex_ofReal, Complex.norm_real,Real.norm_eq_abs] at h

theorem RealWitness.obstruct (hw : RealWitness R s S f) (hs : 2 < s) (ht : t < s) :
    ¬ GroupNice R t := by
  have hd := observable_dom S (f := fun x => (f x : ℂ)) hw.L2.ofReal
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hw.unit)
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    hw.mean,Real.sq_sqrt (beta_pos hs).le] at hd
  apply hd.obstruct _ hs le_rfl ht
  intro r hr
  rw [autoReal,real_as_complex,hw.vanish r hr,Complex.ofReal_zero,Complex.zero_re]

end Sharp
