module
public import Revision.Special

/-! Scalar central matrices and their action on individual entries. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {q : ℕ}

def scalarSU (z : ℂ) (hu : ‖z‖ = 1) (ht : z^q = 1) : SU q :=
  ⟨z • (1 : Mat q), by
    rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff,det_smul]
    refine ⟨?_,by simp [ht]⟩
    have hz : z * star z = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
      simp
    rw [star_eq_conjTranspose,conjTranspose_smul,conjTranspose_one,smul_mul_assoc,
      one_mul,smul_smul,hz,one_smul]⟩

theorem scalar_pow (z : ℂ) (hu : ‖z‖ = 1) (ht : z^q = 1) :
    scalarSU z hu ht ^ q = 1 := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  change (z • (1 : Mat q))^q = 1
  rw [smul_pow,one_pow,ht,one_smul]

theorem scalar_left (z : ℂ) (hu : ‖z‖ = 1) (ht : z^q = 1) (A : SU q) :
    (scalarSU z hu ht * A).val = z • A.val :=
  (smul_mul_assoc z (1 : Mat q) A.val).trans (by rw [one_mul])

theorem scalar_central (z : ℂ) (hu : ‖z‖ = 1) (ht : z^q = 1) (A : SU q) :
    scalarSU z hu ht * A = A * scalarSU z hu ht := by
  apply Subtype.ext
  rw [scalar_left]
  change _ = A.val * (z • (1 : Mat q))
  rw [mul_smul_comm,mul_one]

theorem ch_order (hq : 0 < q) : ch 1 (root q)^q = 1 := by
  rw [← ch_nat,ch,natCast_zsmul,root_order hq]
  simp

def centre (q : ℕ) [NeZero q] : SU q :=
  scalarSU (ch 1 (root q)) (ch_norm _ _) (ch_order (NeZero.pos q))

theorem act [NeZero q] (A : SU q) (i j : Fin q) :
    (centre q * A).val i j = ch 1 (root q) * A.val i j := by
  rw [centre,scalar_left,Matrix.smul_apply,smul_eq_mul]

end Katznelson.CentralShift
end
