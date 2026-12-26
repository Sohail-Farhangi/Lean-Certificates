module

public import IET.ClockLong
public import IET.QuotientPhase

/-!
# The Laurent action on Hom and the scalar quotient

For an actual word path, the rational dual-line construction and the
period filtration use the same transport. In particular the right factor of
the tensor action is not the inverse transpose. The inverse transpose enters
when interpreting a matrix as a linear map on the dual space.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open IET.Coefficient IET.QuotientLine
open scoped Matrix

variable {ι Δ F R : Type*} [AddCommGroup Δ] [Field F] [Fintype ι]

/-- This functional is defined on the entire matrix space. Use it on the
annihilator of the kernel of the test, where it does not depend on the
choice of frame C. -/
def evalFrame (C : Matrix ι ι F) : Matrix ι ι F →ₗ[F] F where
  toFun M := (C * M).trace
  map_add' M N := by rw [Matrix.mul_add,Matrix.trace_add]
  map_smul' c M := by rw [Matrix.mul_smul,Matrix.trace_smul]; rfl

variable [CommRing R] [Algebra F R] [DecidableEq ι]

abbrev visible (F : Type*) [Field F] [Algebra F R] (J : Matrix ι ι R) :
    Submodule F (Matrix ι ι F) :=
  dualV (N := Matrix ι ι F) (tracePair F ι) (test F J)

theorem visible_one [Nontrivial R] (J : Matrix ι ι R) {C : Matrix ι ι F}
    (hC : test F J C = 1) : ∃ M ∈ visible F J, evalFrame C M = 1 := by
  obtain ⟨M,hM⟩ := dualCoord_surj (tracePair F ι) (test F J) hC 1
  exact ⟨M,M.property,hM⟩

variable {u v u' v' : List ι} {w : ι → List ι} (m : Moves u v u' v' w)
  (φ : Laurent Δ →+* F) (g : ι → Δ)

def Moves.tensor : Matrix ι ι F ≃ₗ[F] Matrix ι ι F :=
  tensorAction (m.B_unit φ g).unit ((Matrix.isUnit_transpose _).mpr (m.B_unit φ (-g))).unit

theorem Moves.tensor_apply (M : Matrix ι ι F) :
    m.tensor φ g M = B φ g w * M * (B φ (-g) w)ᵀ := rfl

theorem Moves.tensor_hom (M : Matrix ι ι F) (y : ι → F) :
    m.tensor φ g M *ᵥ m.reverse φ g y = B φ g w *ᵥ (M *ᵥ y) := by
  rw [m.tensor_apply,← Matrix.mulVec_mulVec,m.reverse_matrix,← Matrix.mulVec_mulVec]

theorem Moves.tensor_visible {b : F} (hb : b ≠ 0) (J J' : Matrix ι ι R)
    (h : J' = b⁻¹ • (extend F R ι (B φ g w) * J * extend F R ι (B φ (-g) w)ᵀ))
    (M : Matrix ι ι F) : m.tensor φ g M ∈ visible F J' ↔ M ∈ visible F J :=
  (matrixStep (m.B_unit φ g).unit ((Matrix.isUnit_transpose _).mpr (m.B_unit φ (-g))).unit
    b hb J J' h).dual_iff M

theorem Moves.tensor_scalar {b : F} (hb : b ≠ 0) (J J' : Matrix ι ι R)
    (h : J' = b⁻¹ • (extend F R ι (B φ g w) * J * extend F R ι (B φ (-g) w)ᵀ))
    {C C' : Matrix ι ι F} (hC : test F J C = 1) (hC' : test F J' C' = 1)
    (M : Matrix ι ι F) (hM : M ∈ visible F J) :
    evalFrame C' (m.tensor φ g M) = b * evalFrame C M :=
  (matrixStep (m.B_unit φ g).unit ((Matrix.isUnit_transpose _).mpr (m.B_unit φ (-g))).unit
    b hb J J' h).dual_scalar hC hC' ⟨M,hM⟩

end IET.Slide

end
