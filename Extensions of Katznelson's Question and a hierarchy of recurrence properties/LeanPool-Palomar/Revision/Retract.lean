module
public import Revision.Joined

/-! A determinant-one retraction. Correct just one row along a unitary path. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {q : ℕ} [NeZero q]

def diagonalFix (u : unitary (Mat q)) (i : Fin q) :=
  if i = 0 then conj u.val.det else 1

def retract (u : unitary (Mat q)) : SU q :=
  ⟨diagonal (diagonalFix u) * u.val, by
    have h : u.val * u.valᴴ = 1 := u.property.2
    have e := congrArg Matrix.det h
    rw [Matrix.det_mul,det_conjTranspose,det_one] at e
    rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff,star_eq_conjTranspose,
      conjTranspose_mul,← mul_assoc, mul_assoc (diagonal _) u.val u.valᴴ, h, mul_one,
      diagonal_conjTranspose,diagonal_mul_diagonal,det_mul,det_diagonal]
    constructor
    · rw [← diagonal_one]
      congr 1
      funext i
      by_cases hi : i = 0
      · simpa [diagonalFix,hi,mul_comm] using e
      simp [diagonalFix,hi]
    · simpa [diagonalFix,mul_comm] using e⟩

theorem retract_cont : Continuous (retract (q:=q)) := by
  apply Continuous.subtype_mk
  apply Continuous.mul _ continuous_subtype_val
  refine continuous_matrix fun i j => ?_
  by_cases h : i = j
  · subst j
    simp only [diagonal_apply_eq,diagonalFix]
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      exact continuous_subtype_val.matrix_det.star
    simp only [ite_eq_right hi]
    exact continuous_const
  simp only [diagonal_apply_ne _ h]
  exact continuous_const

def asU (x : SU q) : unitary (Mat q) := ⟨x.val,uni x⟩

theorem retract_id (x : SU q) : retract (asU x) = x := by
  apply Subtype.ext
  have he : diagonalFix (asU x) = fun _ => 1 := by
    ext i
    simp [diagonalFix,asU,determinant]
  change diagonal (diagonalFix _) * x.val = x.val
  rw [he,diagonal_one,one_mul]

theorem joined_one (x : SU q) : Joined 1 x := by
  have h := (joined_matrix (asU x)).map retract_cont
  change Joined (retract (asU (1 : SU q))) _ at h
  rwa [retract_id,retract_id] at h

instance pathSU : PathConnectedSpace (SU q) :=
  ⟨⟨1⟩,fun x y => (joined_one x).symm.trans (joined_one y)⟩

end Katznelson.CentralShift
end
