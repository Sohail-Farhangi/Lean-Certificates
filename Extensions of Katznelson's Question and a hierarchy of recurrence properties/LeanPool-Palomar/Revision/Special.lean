module
public import Katznelson.Characters
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The matrix groups in Sections 11 and 17, with the operator norm metric. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

abbrev SU (q : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin q) ℂ)
abbrev Mat (q : ℕ) := Matrix (Fin q) (Fin q) ℂ
variable {q : ℕ}

theorem uni (A : SU q) : A.val ∈ unitary (Mat q) := A.property.1

theorem determinant (A : SU q) : A.val.det = 1 := A.property.2

instance topSU : IsTopologicalGroup (SU q) := by
  let : ContinuousInv (SU q) :=
    ⟨(continuous_subtype_val.star : Continuous (fun A : SU q => star A.val)).subtype_mk _⟩
  exact IsTopologicalGroup.mk

instance compactSU [NeZero q] : CompactSpace (SU q) := by
  apply isCompact_iff_compactSpace.mp
  have he : (Matrix.specialUnitaryGroup (Fin q) ℂ : Set (Mat q)) =
      {A | A * star A = 1} ∩ {A | A.det = 1} := by
    ext A
    exact mem_specialUnitaryGroup_iff.trans (and_congr_left' mem_unitaryGroup_iff)
  refine (isCompact_closedBall (0 : Mat q) 1).of_isClosed_subset ?_ (fun A h => ?_)
  · rw [he]
    exact (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  · rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary (uni ⟨A,h⟩)]

theorem left (A B C : SU q) : dist (A*B) (A*C) = dist B C := by
  change dist (A.val * B.val) (A.val * C.val) = dist B.val C.val
  rw [dist_eq_norm,dist_eq_norm,← mul_sub,CStarRing.norm_mem_unitary_mul _ (uni A)]

theorem right (A B C : SU q) : dist (B*A) (C*A) = dist B C := by
  change dist (B.val * A.val) (C.val * A.val) = dist B.val C.val
  rw [dist_eq_norm,dist_eq_norm,← sub_mul,CStarRing.norm_mul_mem_unitary _ (uni A)]

theorem column (A : SU q) (j : Fin q) : ∃ i, A.val i j ≠ 0 := by
  by_contra! h
  have he := congrArg (fun B : Mat q => B j j) (mem_unitaryGroup_iff'.mp (uni A))
  simp [Matrix.mul_apply,h] at he

theorem entry (i j : Fin q) : Continuous (fun A : SU q => A.val i j) :=
  continuous_subtype_val.matrix_elem _ _

end Katznelson.CentralShift
end
