module

public import Mathlib.Analysis.Fourier.AddCircle
public import Sharp.Parameters

/-! # The circle, characters and the measure convention of Definition 1.1 -/

@[expose] public section

noncomputable section
open Real MeasureTheory

namespace Sharp

open scoped ComplexConjugate

abbrev Torus := AddCircle (1:ℝ)

def charT (k : ℤ) (x : Torus) : ℂ := fourier k x

@[fun_prop] theorem charT_cont (k : ℤ) : Continuous (charT k) := (fourier k).continuous

@[simp] theorem charT_zero (x : Torus) : charT 0 x = 1 := fourier_zero
@[simp] theorem charT_at_zero (k : ℤ) : charT k 0 = 1 := fourier_eval_zero k
@[simp] theorem norm_charT (k : ℤ) (x : Torus) : ‖charT k x‖ = 1 := Circle.norm_coe _

theorem charT_neg (k : ℤ) (x : Torus) : charT (-k) x = conj (charT k x) := fourier_neg

theorem charT_plus (k l : ℤ) (x : Torus) :
    charT (k+l) x = charT k x * charT l x := fourier_add

theorem charT_sub (k l : ℤ) (x : Torus) :
    charT (k-l) x = charT k x * conj (charT l x) := by
  rw [sub_eq_add_neg,charT_plus,charT_neg]

theorem charT_mul (k l : ℤ) (x : Torus) : charT (k*l) x = charT k (l • x) := by
  simp only [charT,fourier_apply,mul_smul]

theorem charT_neg_arg (k : ℤ) (x : Torus) : charT k (-x) = charT (-k) x := by
  simp only [charT,fourier_apply,neg_smul,smul_neg]

theorem charT_add_arg (k : ℤ) (x y : Torus) : charT k (x+y) = charT k x * charT k y := by
  simp only [charT,fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem charT_real (k : ℤ) (t : ℝ) :
    (charT k (t : Torus)).re = Real.cos (2 * π * k * t) := by
  rw [charT, fourier_coe_apply]
  have he : (2 * π * Complex.I * k * t / (1:ℝ) : ℂ) = ((2 * π * k * t : ℝ):ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I_re]

abbrev haarT : Measure Torus := AddCircle.haarAddCircle

theorem haar_char (k : ℤ) :
    (∫ x, charT k x ∂haarT) = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
  change (∫ x : Torus, fourier (-0) x • fourier k x ∂haarT) = _ at h
  simp only [neg_zero,fourier_zero,one_smul] at h
  by_cases hk : k = 0
  · subst k
    simp
  · rw [ite_eq_right hk]
    exact h.trans (Pi.single_eq_of_ne (Ne.symm hk) _)

def hat (μ : Measure Torus) (k : ℤ) : ℂ := ∫ x, charT (-k) x ∂μ

def SymmetricLaw (μ : Measure Torus) : Prop := μ.map (fun x => -x) = μ

def VdC (R : Set ℕ) : Prop :=
  ∀ μ : Measure Torus, IsProbabilityMeasure μ → (∀ r ∈ R, hat μ r = 0) → μ.real {0} = 0

end Sharp
