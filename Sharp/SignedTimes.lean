module

public import Sharp.Questions
public import Sharp.Limsup
public import Mathlib.Algebra.Polynomial.Roots

/-! # Removing signs and polynomial zeros -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace Sharp

namespace Paper

theorem eval_eventually_nonzero {p : Polynomial ℤ} (hp : p ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → p.eval (n:ℤ) ≠ 0 := by
  obtain ⟨z,hz⟩ := (Polynomial.finite_setOfPred_isRoot hp).bddAbove
  refine ⟨z.natAbs,?_⟩
  intro n hn he
  have : (n:ℤ) ≤ z := hz (show p.IsRoot n from he)
  omega

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem signed_corr {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (k : ℤ) :
    μ.real (A ∩ integerIterate T k ⁻¹' A) =
      μ.real (A ∩ (T : X → X)^[k.natAbs] '' A) := by
  unfold integerIterate
  split
  · have h₁ : Function.LeftInverse T.symm T := T.symm_apply_apply
    have h₂ : Function.LeftInverse T T.symm := T.apply_symm_apply
    have he : (T.symm : X → X)^[k.natAbs] ⁻¹' A = (T : X → X)^[k.natAbs] '' A := by
      ext x
      constructor
      · exact fun hx => ⟨_,hx,h₂.iterate _ _⟩
      · rintro ⟨y,hy,rfl⟩
        simpa only [Set.mem_preimage,h₁.iterate _ y] using hy
    rw [he]
  · exact forward_corr T hT hA _

end Paper

end Sharp
