module

public import PCoeff.AbsoluteLattice

/-! # The intersection form factors through the quotient -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)


theorem column_form (hp : p.Valid) (x : Fin k → ℝ) : form p *ᵥ x = -height p x := by
  rw [← applied,← mulVec_transpose,skew hp,neg_mulVec,neg_neg]

def symp := B.incᵀ * form p * B.inc

theorem right (hp : p.Valid) : form p * B.inc * B.cut = form p := by
  apply cols_ext
  intro x
  rw [← mulVec_mulVec,← mulVec_mulVec,B.restore,column_form hp,column_form hp,B.projects]

theorem left (hp : p.Valid) : B.cutᵀ * (B.incᵀ * form p) = form p := by
  have he := congrArg Matrix.transpose (B.right hp)
  rwa [transpose_mul,transpose_mul,skew hp,Matrix.mul_neg,Matrix.mul_neg,neg_inj] at he

theorem factor_symp (hp : p.Valid) : B.cutᵀ * B.symp * B.cut = form p := by
  rw [symp,← Matrix.mul_assoc,B.left hp,B.right hp]

theorem skew_symp (hp : p.Valid) : B.sympᵀ = -B.symp := by
  rw [symp,transpose_mul,transpose_mul,transpose_transpose,skew hp,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc]

end Frame

end Absolute

end PMix.Fixed
