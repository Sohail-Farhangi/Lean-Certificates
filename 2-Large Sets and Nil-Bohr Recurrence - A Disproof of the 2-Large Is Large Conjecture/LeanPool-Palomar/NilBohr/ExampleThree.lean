module

public import NilBohr.CanonicalRepresentatives
public import NilBohr.MatrixDecoding

/-!
# The explicit four-by-four calculation in Example 3.9

This is the displayed example with arbitrary real entries `x,y,z`; substituting
the three monomials gives the paper's formula. All six strict upper entries
are checked, including the negative signs in the first two adjacent entries
and the positive sign in the terminal adjacent entry.
-/

@[expose] public section

noncomputable section

namespace NilBohr.ExampleThree

open Matrix PolynomialRounding CanonicalRepresentative MatrixDecoding
open scoped BigOperators

/-- Centered fractional part, with the paper's half-open endpoint convention. -/
def centered (x : ℝ) : ℝ := x - (round x : ℝ)

/-- The first matrix in Example 3.9. -/
def input (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -x, 0, 0;
     0, 1, -y, 0;
     0, 0, 1, z;
     0, 0, 0, 1]

/-- The entire integer correction matrix displayed in Example 3.9. -/
def correction (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -round (-x), -round (x * (round (-y) : ℝ)),
       -round (x * (round (y * (round z : ℝ)) : ℝ));
     0, 1, -round (-y), -round (y * (round z : ℝ));
     0, 0, 1, -round z;
     0, 0, 0, 1]

/-- The displayed matrix of centered residuals. -/
def residual (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, centered (-x), centered (x * (round (-y) : ℝ)),
       centered (x * (round (y * (round z : ℝ)) : ℝ));
     0, 1, centered (-y), centered (y * (round z : ℝ));
     0, 0, 1, centered z;
     0, 0, 0, 1]

/-- Every entry of the explicit product identity, not just the last column. -/
theorem explicit_product (x y z : ℝ) :
    input x y z * realMatrix (correction x y z) = residual x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [input, correction, residual, realMatrix, Matrix.mul_apply,
      Fin.sum_univ_succ, centered] <;> ring

theorem input_unitUpper (x y z : ℝ) : UnitUpper (input x y z) := by
  constructor
  · intro i j hji
    fin_cases i <;> fin_cases j <;> norm_num [input] at *
  · intro i
    fin_cases i <;> norm_num [input]

theorem correction_unitUpper (x y z : ℝ) :
    UnitUpper (realMatrix (correction x y z)) := by
  constructor
  · intro i j hji
    fin_cases i <;> fin_cases j <;> norm_num [correction, realMatrix] at *
  · intro i
    fin_cases i <;> norm_num [correction, realMatrix]

theorem correction_integral (x y z : ℝ) :
    IntegralMatrix (realMatrix (correction x y z)) :=
  fun i j => IsIntegralReal.intCast (correction x y z i j)

theorem residual_unitUpper (x y z : ℝ) : UnitUpper (residual x y z) := by
  rw [← explicit_product]
  exact unitUpper_mul _ _ (input_unitUpper x y z) (correction_unitUpper x y z)

/-- Every strict upper entry belongs to `[-1/2,1/2)`, including at ties. -/
theorem residual_centered (x y z : ℝ) :
    InUnitBox (fun _ _ => -(1 / 2 : ℝ)) (residual x y z) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [residual] at *
  all_goals exact centered_round_bounds _

/-- The displayed correction is the unique integral unitriangular correction
into the centered box. This verifies the assertion that the displayed product
is the canonical representative, rather than merely one product identity. -/
theorem explicit_canonical_unique (x y z : ℝ)
    (C : Matrix (Fin 4) (Fin 4) ℝ) (hC : UnitUpper C) (hiC : IntegralMatrix C)
    (hbox : InUnitBox (fun _ _ => -(1 / 2 : ℝ)) (input x y z * C)) :
    C = realMatrix (correction x y z) ∧ input x y z * C = residual x y z := by
  have hcorrection := canonical_correction_unique
    (input x y z) C (realMatrix (correction x y z))
    (fun _ _ => -(1 / 2 : ℝ)) (input_unitUpper x y z) hC
    (correction_unitUpper x y z) hiC (correction_integral x y z) hbox
    (by rw [explicit_product]; exact residual_centered x y z)
  exact ⟨hcorrection, by rw [hcorrection, explicit_product]⟩

/-- The top-right residual is exactly the centered nested expression. -/
theorem top_right_residual (x y z : ℝ) :
    residual x y z 0 3 = centered (x * (round (y * (round z : ℝ)) : ℝ)) := rfl

theorem top_right_integerDistance (x y z : ℝ) :
    integerDistance (x * (round (y * (round z : ℝ)) : ℝ)) =
      |residual x y z 0 3| := rfl

/-- The monomial substitution in the paper, with the syntactic expression
explicitly recorded as a `SpecialGP`. -/
theorem specialGP_example (α β γ : ℝ) (u v w : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (t : ℝ) :
    let P := SpecialGP.nest α u hu (SpecialGP.nest β v hv (SpecialGP.atom γ w hw))
    input (α * t ^ u) (β * t ^ v) (γ * t ^ w) *
        realMatrix (correction (α * t ^ u) (β * t ^ v) (γ * t ^ w)) =
      residual (α * t ^ u) (β * t ^ v) (γ * t ^ w) ∧
    integerDistance (P.eval t) =
      |residual (α * t ^ u) (β * t ^ v) (γ * t ^ w) 0 3| := by
  exact ⟨explicit_product _ _ _, rfl⟩

end NilBohr.ExampleThree
