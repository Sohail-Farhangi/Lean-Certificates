module

public import Sharp.Statements
public import Sharp.Bridges

/-! # Certificate targets for Theorem 2.1 and Appendix A -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Theorem 2.1: ordered Hamming pairs and the uniform logarithmic error. -/
theorem theorem_2_1 (γ : ℝ) (hg : 0 < γ) (hg' : γ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      Tendsto (fun n : ℕ => C * ((log ((n:ℝ)+1))^2 / n)) atTop (𝓝 0) ∧
      ∀ n ≥ N, ∀ d : ℕ, (d:ℝ) = (1-γ)*n → Even d →
        ∀ B : Finset (Paper.V n),
          2 * (Paper.density B / 2) ^ (1/γ) - C * ((log ((n:ℝ)+1))^2 / n) ≤
            Paper.probability B d := by
  obtain ⟨C,hC,N,h⟩ := density_Frankl_Rodl hg hg'
  refine ⟨C,hC,N,?_,?_⟩
  · simpa only [logErr,mul_zero] using logErr_tendsto.const_mul C
  · intro n hn d hd he B
    rw [paper_prob]
    exact h n hn d hd he B

/-- Lemma A.1, including t=1 and p=1. -/
theorem lemma_A_1 (p t : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (((1+t)^p+(1-t)^p)/2)^(2/p) ≤ 1-(1-p)*t^2 := by
  exact scalar_bound hp hp' ht ht'

/-- Lemma A.2 for arbitrary nonnegative functions and signed noise. -/
theorem lemma_A_2 (n : ℕ) (ρ : ℝ) (hr : |ρ| < 1)
    (f g : Paper.V n → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    Paper.normP (1-|ρ|) f * Paper.normP (1-|ρ|) g ≤ Paper.bracket f (Paper.noise ρ g) := by
  exact reverse_hypercontractivity hr f g hf hg

/-- The set version in Lemma A.2. -/
theorem lemma_A_2_sets (n : ℕ) (ρ : ℝ) (hr : |ρ| < 1) (B : Finset (Paper.V n)) :
    Paper.density B ^ (2/(1-|ρ|)) ≤ Paper.bracket (fun x => if x ∈ B then 1 else 0)
      (Paper.noise ρ (fun x => if x ∈ B then 1 else 0)) := by
  exact noise_indicator hr B

/-- Lemma A.3: low degree, reflection and middle degree, without asymptotic notation. -/
theorem lemma_A_3 (n d k : ℕ) (hd : 0 < d) (hdn : d < n) (hk : k ≤ n) :
    |Paper.eigen n d k - (1 - 2*(d:ℝ)/n)^k| ≤ (k:ℝ)*(k-1:ℕ)/n ∧
    Paper.eigen n d (n-k) = (-1)^d * Paper.eigen n d k ∧
    |Paper.eigen n d k| ≤ ((n:ℝ)+1)*(((d:ℝ)/n)^2 + (1-d/(n:ℝ))^2)^min k (n-k) := by
  exact spectral_estimates hd hdn hk

/-- Lemma A.4, the operator norm bound in its homogeneous all-vectors form. -/
theorem lemma_A_4 (η : ℝ) (hη : 0 < η) (hη' : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, η*n ≤ d → (d:ℝ)+1 ≤ (1-η)*n →
      ∀ f : Paper.V n → ℝ, Paper.norm2 (Paper.errorOp d f) ≤
        C * ((log ((n:ℝ)+1))^2/n) * Paper.norm2 f := by
  obtain ⟨C,hC,N,h⟩ := operator_comparison hη hη'
  exact ⟨C,hC,N,fun n hn d hl hu f => (h n hn d hl hu f).1⟩

/-- The parity example at the end of Appendix A. -/
theorem odd_distances (n : ℕ) (hn : 0 < n) :
    ∃ B : Finset (Paper.V n), Paper.density B = 1/2 ∧
      ∀ d : ℕ, Odd d → Paper.pairs B d = ∅ := by
  obtain ⟨B,hB,h⟩ := odd_distance_failure hn
  exact ⟨B,hB,fun d hd => (paper_pairs B d).trans (h d hd)⟩

end Certified

end Sharp
