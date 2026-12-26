module

public import IET.BoundaryPolynomial
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Rational agreement and denominator clearing
The lattice ring is the ordinary complex additive monoid algebra of the full lattice.
The denominator of a nonzero formal fraction is nonzero almost everywhere, even on a
phase law with singular coordinate. Rational equality is stated by cross multiplication.
-/

@[expose] public section

noncomputable section

namespace IET.Boundary

open MeasureTheory Finset

variable {k : ℕ}

def evalMonomial (z : Fin k → Circle) : Multiplicative (Fin k → ℤ) →* ℂ where
  toFun v := ∏ i, (z i : ℂ) ^ v.toAdd i
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add₀ (Circle.coe_ne_zero _), prod_mul_distrib]

def evaluation (z : Fin k → Circle) :
    AddMonoidAlgebra ℂ (Fin k → ℤ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ _ (evalMonomial z)

variable [MeasurableSpace Circle] [BorelSpace Circle] (μ : Fin k → Measure Circle)
  [∀ j, NullSingletonClass (μ j)] [∀ j, SigmaFinite (μ j)]

theorem denominator_ne_zero {p : AddMonoidAlgebra ℂ (Fin k → ℤ)} (hp : p ≠ 0) :
    ∀ᵐ z ∂Measure.pi μ, evaluation z p ≠ 0 := by
  have hne : p.coeff ≠ 0 := fun h ↦ hp (AddMonoidAlgebra.ext h)
  obtain ⟨a,ha⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hz := evalBox_unique μ p.coeff.support id p.coeff a ha (Finsupp.mem_support_iff.mp ha)
    (fun _ _ h ↦ h)
  filter_upwards [hz] with z h
  rw [evaluation, AddMonoidAlgebra.lift_apply']
  exact h

/-- Positive-measure agreement of two quotients implies formal equality. -/
theorem rational_agreement (p q a b : AddMonoidAlgebra ℂ (Fin k → ℤ))
    (hq : q ≠ 0) (hb : b ≠ 0) {E : Set (Fin k → Circle)} (hE : 0 < Measure.pi μ E)
    (h : ∀ᵐ z ∂(Measure.pi μ).restrict E,
      evaluation z p / evaluation z q = evaluation z a / evaluation z b) :
    p * b = a * q := by
  by_contra hn
  have hz := denominator_ne_zero μ (sub_ne_zero.mpr hn)
  have h' : ∀ᵐ _z ∂(Measure.pi μ).restrict E, False := by
    filter_upwards [h, ae_restrict_of_ae hz, ae_restrict_of_ae (denominator_ne_zero μ hq),
      ae_restrict_of_ae (denominator_ne_zero μ hb)] with z he hne hqz hbz
    apply hne
    rw [map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff hqz hbz).mp he
  rw [ae_iff] at h'
  exact hE.ne' (by simpa using h')

end IET.Boundary

end
