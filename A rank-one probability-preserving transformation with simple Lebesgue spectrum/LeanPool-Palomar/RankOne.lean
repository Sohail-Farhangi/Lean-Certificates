module

public import RankOne.Finite
public import RankOne.Orbit
public import RankOne.Equivalence
public import RankOne.Ergodicity

/-!
# A rank-one probability-preserving transformation with simple Lebesgue spectrum

Theorem 1.1, in both the multiplication and the bilateral orbit formulations.
The frequency space is the complex unit circle, with Haar measure normalized
on the whole circle. The proof uses the isomorphism with ℝ/ℤ internally.
-/

@[expose] public section

noncomputable section

namespace RankOne

open MeasureTheory Filter

/-- Theorem 1.1. All the witnesses, including the realization of the
probability space and the unitary equivalence, are constructed here.
The last clause gives the orbit of a single vector as a Hilbert basis. -/
theorem theorem_1_1 :
    ∃ (Y : Type) (_ : MeasurableSpace Y), StandardBorelSpace Y ∧
      ∃ (μ : Measure Y) (_ : IsProbabilityMeasure μ) (τ : Y ≃ᵐ Y),
        Atomless μ ∧ NullSingletonClass μ ∧
        MeasurePreserving τ μ μ ∧ MeasurePreserving τ.symm μ μ ∧
        Ergodic τ μ ∧ IsRankOne τ μ ∧
        ∃ (U : meanZero μ ≃ₗᵢ[ℂ] meanZero μ)
          (J : meanZero μ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.haarMeasure ⊤ : Measure Circle)),
          (∀ f : meanZero μ, (U f : Hilb μ) =ᵐ[μ] (fun x ↦ (f : Hilb μ) (τ.symm x))) ∧
          (∀ f : meanZero μ, J (U f) =ᵐ[(Measure.haarMeasure ⊤ : Measure Circle)]
            (fun z : Circle ↦ (z : ℂ) * J f z)) ∧
          ∃ (f : meanZero μ) (b : HilbertBasis ℤ ℂ (meanZero μ)),
            ∀ k : ℤ, (U ^ k) f = b k := by
  obtain ⟨R⟩ := recipe_exists finite
  obtain ⟨S⟩ := R.realize
  obtain ⟨J,hJ⟩ := S.equivalence
  refine ⟨X,inferInstance,inferInstance,S.μ,S.prob,move,
    S.atomless,S.nullSingleton,S.pres 1,S.pres (-1),S.ergodic,S.rank_one,
    S.action 1,J.trans circleEquiv,?_,?_,S.orbit_basis J hJ⟩
  · intro f
    exact S.U_ae 1 f
  · intro f
    change circleEquiv (J (S.action 1 f)) =ᵐ[circleMeasure] _
    rw [hJ]
    exact circle_multiplier _

end RankOne
