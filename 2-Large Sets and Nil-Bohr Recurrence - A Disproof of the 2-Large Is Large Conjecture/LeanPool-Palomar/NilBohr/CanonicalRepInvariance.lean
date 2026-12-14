module

public import NilBohr.CanonicalRepresentatives

/-!
# The canonical representative is constant on right lattice cosets

Existence and uniqueness provide an actual representative function. Its
right-lattice invariance is proved here without assuming a quotient API.
-/

@[expose] public section
noncomputable section

namespace NilBohr.CanonicalRepresentative

open Matrix WeightedMatrices PolynomialRounding

variable {n : ℕ}

def chosenCorrection (A lo : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    Matrix (Fin n) (Fin n) ℝ := Classical.choose (correction_exists A lo hA)

theorem chosenCorrection_spec (A lo : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    UnitUpper (chosenCorrection A lo hA) ∧ IntegralMatrix (chosenCorrection A lo hA) ∧
      InUnitBox lo (A * chosenCorrection A lo hA) :=
  Classical.choose_spec (correction_exists A lo hA)

def canonicalRep (A lo : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    Matrix (Fin n) (Fin n) ℝ := A * chosenCorrection A lo hA

theorem canonicalRep_mem_box (A lo : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    InUnitBox lo (canonicalRep A lo hA) := (chosenCorrection_spec A lo hA).2.2

theorem canonicalRep_mul_lattice (A γ lo : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (hγ : UnitUpper γ) (hiγ : IntegralMatrix γ) :
    canonicalRep (A * γ) lo (unitUpper_mul A γ hA hγ) = canonicalRep A lo hA := by
  let B := chosenCorrection A lo hA
  let C := chosenCorrection (A * γ) lo (unitUpper_mul A γ hA hγ)
  have hB := chosenCorrection_spec A lo hA
  have hC := chosenCorrection_spec (A * γ) lo (unitUpper_mul A γ hA hγ)
  have hunique : γ * C = B := canonical_correction_unique A (γ * C) B lo hA
    (unitUpper_mul γ C hγ hC.1) hB.1 (integralMatrix_mul γ C hiγ hC.2.1) hB.2.1
    (by simpa only [← mul_assoc] using hC.2.2) hB.2.2
  change (A * γ) * C = A * B
  rw [mul_assoc, hunique]

end NilBohr.CanonicalRepresentative
