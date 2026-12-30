module

public import Sharp.Statements
public import Sharp.Bridges
public import Sharp.BooleanGaussian

/-! # The Gaussian tail obstruction over the integers and arbitrary countable groups -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Proposition 4.1 on the integer shift. One system works for all exponents and thresholds. -/
theorem proposition_4_1 (E : Set ℕ) (hE : E.Nonempty)
    (c : ℤ → ℝ) (he : ∀ g, c (-g) = c g) (hp : Paper.positiveDefinite c) (hc : c 0 = 1)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (h : ∀ r ∈ E, c r = -a) :
    (∃ (ν : ProbabilityMeasure (ℤ → ℝ)) (T : (ℤ → ℝ) ≃ᵐ (ℤ → ℝ)) (A : ℝ → Set (ℤ → ℝ)),
       MeasurePreserving T ν.toMeasure ν.toMeasure ∧ (∀ u, MeasurableSet (A u)) ∧
       (∀ u ≥ 1, exp (-3/2)/√(2*π) * u⁻¹ * exp (-u^2/2) ≤ ν.toMeasure.real (A u) ∧
         sSup ((fun r => ν.toMeasure.real (A u ∩ (T : _ → _)^[r] ⁻¹' A u)) '' E) ≤
           exp (-(2/(1-a))*u^2/2)) ∧
       ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) →
         Tendsto (fun u => sSup ((fun r => ν.toMeasure.real (A u ∩ (T : _ → _)^[r] ⁻¹' A u) /
           ν.toMeasure.real (A u)^t) '' E)) atTop (𝓝 0)) ∧
    ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) → ¬ Paper.nicely E t := by
  obtain ⟨⟨ν,T,A,hT,hA,hu,ht⟩,hn⟩ :=
    gaussian_obstruction hE (c := c) ⟨hc,he,hp⟩ h ha ha'
  refine ⟨⟨ν,T,A,hT,hA,fun u h1 => ⟨(hu u h1).1,?_⟩,ht⟩,
    fun t ht ht' e => hn t ht ht' (nice_iff_image.mpr e)⟩
  apply csSup_le (hE.image _)
  rintro _ ⟨r,hr,rfl⟩
  exact (hu u h1).2 r hr

/-- The group version of Proposition 4.1 in Remark B.3; commutativity is not required. -/
theorem proposition_4_1_groups (G : Type) [AddGroup G] [Countable G]
    (E : Set G) (hE : E.Nonempty) (c : G → ℝ)
    (he : ∀ g, c (-g) = c g) (hp : Paper.positiveDefinite c) (hc : c 0 = 1)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (h : ∀ r ∈ E, c r = -a) :
    ∃ (ν : ProbabilityMeasure (G → ℝ)) (T : G → (G → ℝ) → (G → ℝ)) (A : ℝ → Set (G → ℝ)),
      Paper.acts ν.toMeasure T ∧ (∀ u, MeasurableSet (A u)) ∧
      (∀ u ≥ 1, exp (-3/2)/√(2*π) * u⁻¹ * exp (-u^2/2) ≤ ν.toMeasure.real (A u) ∧
        sSup ((fun r => ν.toMeasure.real (A u ∩ T r ⁻¹' A u)) '' E) ≤ exp (-(2/(1-a))*u^2/2)) ∧
      ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) →
        Tendsto (fun u => sSup ((fun r => ν.toMeasure.real (A u ∩ T r ⁻¹' A u) /
          ν.toMeasure.real (A u)^t) '' E)) atTop (𝓝 0) := by
  obtain ⟨ν,T,A,hA,hu,ht⟩ := (gaussian_group hE (c := c) ⟨hc,he,hp⟩ h ha ha').1
  refine ⟨ν,T.T,A,action_acts T,hA,fun u h1 => ⟨(hu u h1).1,?_⟩,ht⟩
  apply csSup_le (hE.image _)
  rintro _ ⟨r,hr,rfl⟩
  exact (hu u h1).2 r hr

end Certified

end Sharp
