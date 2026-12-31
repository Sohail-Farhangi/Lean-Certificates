module

public import PMix.DFT

/-! # Exact Parseval identity for finite sums on a grid -/
@[expose] public section
noncomputable section
open PMix.Tower Finset
open scoped ComplexConjugate
namespace PMix.Sampling

def poly (S : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) := ∑ i ∈ S, a i * phase (x * i)

variable {G : ℕ} {S : Finset ℕ}

theorem discrete (h : ∀ i ∈ S, i < G) (a : ℕ → ℂ) :
    ∑ r ∈ range G, ‖poly S a (r / (G:ℝ))‖^2 = (G:ℝ) * ∑ i ∈ S, ‖a i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,Complex.ofReal_pow,
    ← Complex.mul_conj']
  simp only [poly,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · trans ∑ _ ∈ range G, a i * conj (a i)
    · refine sum_congr rfl fun r _ ↦ ?_
      rw [mul_mul_mul_comm,Complex.mul_conj' (phase _),norm_phase]
      simp
    simp
  intro j hj hn
  trans (a j * conj (a i)) *
    ∑ r ∈ range G, phase (r / (G:ℝ) * j) * conj (phase (r / (G:ℝ) * i))
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _
  rw [off_diag (h j hj) (h i hi) hn,mul_zero]

end PMix.Sampling
