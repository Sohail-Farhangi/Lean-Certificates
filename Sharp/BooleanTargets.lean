module

public import Sharp.Statements
public import Sharp.Bridges
public import Sharp.UnitNorm
public import Sharp.BooleanGaussian
public import Sharp.BooleanAtom
public import Sharp.CharacterSpace

/-! # Certificate targets for Appendix B -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Theorem B.1: exact exponent and bounded real witness on the direct sum. -/
theorem theorem_B_1 (s : ℝ) (hs : 2 < s) :
    ∃ R : Set Paper.G₂, Paper.sharp₂ R s := by
  obtain ⟨R,hR,h⟩ := boolean_main hs
  exact ⟨R,paper_sharp₂ hR h⟩

/-- The measurable character model is exhaustive, with unique coordinates. -/
theorem boolean_characters (u : Paper.G₂ → ℂ) (hu : u 0 = 1)
    (h : ∀ g h, u (g+h) = u g * u h) :
    ∃! ω : Paper.Dual₂, u = fun g => (Paper.char₂ g ω : ℂ) := by
  exact char_representation ⟨hu,h⟩

/-- Remark B.3, upper bound for arbitrary probability measures. -/
theorem remark_B_3_atom (s : ℝ) (hs : 2 < s) (R : Set Paper.G₂) (hR : Paper.nice₂ R s)
    (σ : Measure Paper.Dual₂) [IsProbabilityMeasure σ]
    (hz : ∀ g ∈ R, (∫ ω, Paper.char₂ g ω ∂σ) = 0) :
    σ.real {0} ≤ (s-2)/(2*(s-1)) := by
  exact boolean_atom_optimal hs (paper_group_iff.mp hR) σ hz

/-- Remark B.3, the universal normalized-observable bound (even for complex observables). -/
theorem remark_B_3_mean (s : ℝ) (hs : 2 < s) (R : Set Paper.G₂) (hR : Paper.nice₂ R s)
    {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Paper.G₂ → X → X) (hT : Paper.acts μ T)
    (f : X → ℂ) (hf : MemLp f 2 μ) (h1 : eLpNorm f 2 μ = 1)
    (hz : ∀ g ∈ R, (∫ x, f (T g x) * conj (f x) ∂μ) = 0) :
    ‖∫ x, f x ∂μ‖ ≤ √((s-2)/(2*(s-1))) := by
  exact observable_optimal hs (paper_group_iff.mp hR) (makeAction hT) hf
    (integral_norm_square_one hf h1) hz

/-- The same bound for real functions. -/
theorem remark_B_3_real (s : ℝ) (hs : 2 < s) (R : Set Paper.G₂) (hR : Paper.nice₂ R s)
    {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Paper.G₂ → X → X) (hT : Paper.acts μ T)
    (f : X → ℝ) (hf : MemLp f 2 μ) (h1 : (∫ x, f x^2 ∂μ) = 1)
    (hz : ∀ g ∈ R, (∫ x, f (T g x) * f x ∂μ) = 0) :
    |∫ x, f x ∂μ| ≤ √((s-2)/(2*(s-1))) := by
  exact real_observable_optimal hs (paper_group_iff.mp hR) (makeAction hT) hf h1 hz

/-- Simultaneous Boolean version, also recording optimal atom attainment and the
Gaussian ratio limit on the very same sets. -/
theorem nested_boolean :
    ∃ R : ℝ → Set Paper.G₂, (∀ s, 2 < s →
      Paper.sharp₂ (R s) s ∧
      (∃ σ : Measure Paper.Dual₂, IsProbabilityMeasure σ ∧
        (∀ r ∈ R s, (∫ ω, Paper.char₂ r ω ∂σ) = 0) ∧ σ.real {0} = (s-2)/(2*(s-1))) ∧
      (∃ (ν : ProbabilityMeasure (Paper.G₂ → ℝ)) (T : Paper.G₂ → (Paper.G₂ → ℝ) →
          (Paper.G₂ → ℝ)) (A : ℝ → Set (Paper.G₂ → ℝ)),
        Paper.acts ν.toMeasure T ∧ (∀ u, MeasurableSet (A u)) ∧
        (∀ u ≥ 1, exp (-3/2)/√(2*π) * u⁻¹ * exp (-u^2/2) ≤ ν.toMeasure.real (A u) ∧
          ∀ r ∈ R s, ν.toMeasure.real (A u ∩ T r ⁻¹' A u) ≤ exp (-s*u^2/2)) ∧
        ∀ t : ℝ, 0 < t → t < s →
          Tendsto (fun u => sSup ((fun r => ν.toMeasure.real (A u ∩ T r ⁻¹' A u) /
            ν.toMeasure.real (A u)^t) '' R s)) atTop (𝓝 0))) ∧
      ∀ s t, 2 < t → t < s → R s ⊂ R t := by
  refine ⟨boolFamily,?_,fun _ _ ht h => boolean_strict ht h⟩
  intro s hs
  obtain ⟨_,ν,_,hj,_,hu,ht⟩ := boolean_gaussian hs
  exact ⟨paper_sharp₂ (bool_zero _) (boolean_extremal hs),boolean_atom_attained hs,
    ν,shift,exceed,action_acts hj.system,measurable_exceed,hu,fun t ht' => ht t ht'.le⟩

end Certified

end Sharp
