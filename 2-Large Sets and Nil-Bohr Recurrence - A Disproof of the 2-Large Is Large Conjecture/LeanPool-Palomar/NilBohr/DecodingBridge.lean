module

public import NilBohr.MatrixDecoding
public import NilBohr.PrincipalIntervals

/-!
# From real integral correction matrices to generalized-polynomial bounds

The approximation construction uses real matrices whose entries are integral.
The exact decoder uses integer matrices. This file bridges those conventions,
including the strict half-unit endpoint needed for nearest-integer rounding.
-/

@[expose] public section
noncomputable section

namespace NilBohr

open Matrix PolynomialRounding

theorem integralMatrix_as_integerMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IntegralMatrix A) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, MatrixDecoding.realMatrix Z = A := by
  classical
  choose Z hZ using hA
  exact ⟨Z, funext fun i => funext fun j => hZ i j⟩

namespace SpecialGP

theorem decoding_of_integral_correction (P : SpecialGP) (t : ℝ)
    (γ E : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℝ)
    (hγ : UnitUpper γ) (hiγ : IntegralMatrix γ)
    (hprod : MatrixDecoding.band (P.monomialVector t) * γ = E)
    (hsmall : ∀ i : Fin (P.extraDepth + 1),
      |E i.castSucc (Fin.last (P.extraDepth + 1))| < 1 / 2) :
    integerDistance (P.eval t) = |E 0 (Fin.last (P.extraDepth + 1))| := by
  obtain ⟨Z, hZ⟩ := integralMatrix_as_integerMatrix γ hiγ
  have hdiag : Z (Fin.last (P.extraDepth + 1)) (Fin.last (P.extraDepth + 1)) = 1 := by
    have heq := congrFun (congrFun hZ (Fin.last (P.extraDepth + 1)))
      (Fin.last (P.extraDepth + 1))
    change (Z _ _ : ℝ) = γ _ _ at heq
    rw [hγ.2] at heq
    exact_mod_cast heq
  have hcenter : ∀ i : Fin (P.extraDepth + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (P.extraDepth + 1)) ∧
      E i.castSucc (Fin.last (P.extraDepth + 1)) < 1 / 2 := by
    intro i
    have hi := abs_lt.mp (hsmall i)
    exact ⟨hi.1.le, hi.2⟩
  exact (P.matrix_decoding t Z E hdiag (by rw [hZ]; exact hprod) hcenter).2

end SpecialGP
end NilBohr
