module

public import PMix.TowerPhase
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # An elementary finite Fourier bound stable under product phases

We use a bilinear bound so that a phase exp(z xᵢ yⱼ) can be inserted by
its absolutely summable power series. This lets us handle real exponents
and independently chosen samples inside each grid cell by rounding to
a finite Fourier matrix. No estimates on derivatives of a cutoff are needed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace PMix.Tower.Grid

def energy (s : Finset ℕ) (a : ℕ → ℂ) : ℝ := ∑ i ∈ s, ‖a i‖^2

def image (t : Finset ℕ) (K : ℕ → ℕ → ℂ) (b : ℕ → ℂ) (i : ℕ) :=
  ∑ j ∈ t, K i j * b j

def test (s t : Finset ℕ) (K : ℕ → ℕ → ℂ) (a b : ℕ → ℂ) :=
  ∑ i ∈ s, ∑ j ∈ t, a i * K i j * b j

def Controlled (s t : Finset ℕ) (K : ℕ → ℕ → ℂ) (N B : ℝ) :=
  ∀ a b : ℕ → ℂ, 2 * ‖test s t K a b‖ ≤ B * (energy s a + N * energy t b)

variable {s t : Finset ℕ} {K : ℕ → ℕ → ℂ} {N B : ℝ}

theorem energy_nonneg (s : Finset ℕ) (a : ℕ → ℂ) : 0 ≤ energy s a :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem test_image (a b : ℕ → ℂ) :
    test s t K a b = ∑ i ∈ s, a i * image t K b i := by
  simp only [image,test,mul_sum,mul_assoc]

theorem controlled_of_energy
    (h : ∀ b, energy s (image t K b) ≤ N * energy t b) : Controlled s t K N 1 := by
  intro a b
  rw [one_mul,test_image]
  have h₁ := mul_le_mul_of_nonneg_left (norm_sum_le s (fun i ↦ a i * image t K b i))
    (show (0:ℝ) ≤ 2 by norm_num)
  refine h₁.trans (le_trans ?_ (add_le_add le_rfl (h b)))
  rw [energy,energy,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [norm_mul]
  linarith only [sq_nonneg (‖a i‖ - ‖image t K b i‖)]

theorem Controlled.energy_le (h : Controlled s t K N B) (hB : 0 < B)
    (b : ℕ → ℂ) : energy s (image t K b) ≤ B^2 * N * energy t b := by
  let v := image t K b
  let a := fun i ↦ conj (v i)
  let b' := fun j ↦ (B:ℂ) * b j
  have hi (i : ℕ) : image t K b' i = B * v i := by
    simp only [image,b',v,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have ht : test s t K a b' = ((B * energy s v : ℝ) : ℂ) := by
    rw [test_image,energy,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hi]
    change conj (v i) * (B * v i) = B * (↑(‖v i‖^2 : ℝ) : ℂ)
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  have h₁ : energy s a = energy s v := by simp [energy,a]
  have h₂ : energy t b' = B^2 * energy t b := by
    simp only [energy,b',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB,
      mul_pow,mul_sum]
  have hh := h a b'
  rw [ht,Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hB.le (energy_nonneg _ _)),h₁,h₂] at hh
  change energy s v ≤ _
  apply le_of_mul_le_mul_left _ hB
  linarith only [hh]

end PMix.Tower.Grid
