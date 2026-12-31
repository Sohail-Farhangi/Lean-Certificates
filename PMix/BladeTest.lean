module

public import PMix.BladeAction

/-! # Pulling back a two-column determinant test -/
@[expose] public section
noncomputable section
open Matrix Module
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {M : Square k} {a b : Row k}

theorem pull_rank (h : IsUnit M) (V : Submodule ℝ (Blade k)) :
    finrank ℝ (pull M V) = finrank ℝ V := by
  refine Eq.trans ?_ ((pushEquiv h).symm.finrank_map_eq V)
  suffices he : pull M V = V.map (pushEquiv h).symm.toLinearMap from by rw [he]
  ext z
  change push M z ∈ V ↔ ∃ v ∈ V, push M⁻¹ v = z
  constructor
  · exact fun hz ↦ ⟨_,hz,push_inverse h z⟩
  · rintro ⟨v,hv,rfl⟩
    rwa [push_inverse' h]

def test (a b : Row k) : Blade k →ₗ[ℝ] ℝ where
  toFun z := a ⬝ᵥ (Matrix.of z *ᵥ b)
  map_add' x y := by
    change a ⬝ᵥ ((Matrix.of x + Matrix.of y) *ᵥ b) = _
    rw [add_mulVec,dotProduct_add]
  map_smul' t x := by
    change a ⬝ᵥ ((t • Matrix.of x) *ᵥ b) = _
    rw [Matrix.smul_mulVec,dotProduct_smul]
    rfl

theorem test_push (M : Square k) (a b : Row k) (z : Blade k) :
    test a b (push M z) = test (M *ᵥ a) (M *ᵥ b) z := by
  change a ⬝ᵥ ((Mᵀ * Matrix.of z * M) *ᵥ b) =
    (M *ᵥ a) ⬝ᵥ (Matrix.of z *ᵥ (M *ᵥ b))
  rw [← mulVec_mulVec,← mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_transpose]

theorem test_cross (a b x y : Row k) :
    test a b (cross x y) = (x ⬝ᵥ a) * (y ⬝ᵥ b) - (y ⬝ᵥ a) * (x ⬝ᵥ b) := by
  have h : Matrix.of (cross x y) = vecMulVec x y - vecMulVec y x := by
    ext i j
    simp only [cross,Matrix.of_apply,Matrix.sub_apply,vecMulVec_apply]
    ring
  change a ⬝ᵥ (Matrix.of (cross x y) *ᵥ b) = _
  rw [h,sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,dotProduct_comm a x,dotProduct_comm a y]
  rfl

def Thin (V : Submodule ℝ (Blade k)) : Prop :=
  ∃ a b : Row k, cross a b ≠ 0 ∧ ∀ z ∈ V, test a b z = 0

theorem Thin.mono {U V : Submodule ℝ (Blade k)} (h : Thin V) (h' : U ≤ V) : Thin U := by
  obtain ⟨a,b,hab,he⟩ := h
  exact ⟨a,b,hab,fun z hz ↦ he _ (h' hz)⟩

theorem cross_col_ne (h : IsUnit M) (ha : cross a b ≠ 0) :
    cross (M *ᵥ a) (M *ᵥ b) ≠ 0 := by
  intro hh
  rw [← vecMul_transpose,← vecMul_transpose,← push_cross] at hh
  have ht : IsUnit Mᵀ := by
    rw [isUnit_iff_isUnit_det,det_transpose]
    exact (isUnit_iff_isUnit_det _).mp h
  apply ha
  rw [← push_inverse ht (cross a b),hh,map_zero]

theorem Thin.pull {V : Submodule ℝ (Blade k)} (hv : Thin V) (h : IsUnit M) :
    Thin (PMix.Wedge.pull M V) := by
  obtain ⟨a,b,hab,he⟩ := hv
  refine ⟨_,_,cross_col_ne h hab,?_⟩
  intro z hz
  rw [← test_push]
  exact he _ hz

end PMix.Wedge
