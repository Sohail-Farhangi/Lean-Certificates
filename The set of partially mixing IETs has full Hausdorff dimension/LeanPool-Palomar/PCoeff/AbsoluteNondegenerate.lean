module

public import PCoeff.AbsoluteForm

/-! # Nondegeneracy of the reduced alternating form -/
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

variable {M N : Matrix (Fin k) (Fin k) ℝ}


theorem symp_test (hp : p.Valid) (v : Fin B.dim → ℝ) :
    B.cutᵀ *ᵥ (B.symp *ᵥ v) = -height p (B.inc *ᵥ v) := by
  rw [← column_form hp,mulVec_mulVec,mulVec_mulVec,← B.factor_symp hp,
    Matrix.mul_assoc _ B.cut,B.cut_inc,Matrix.mul_one]

theorem symp_unit (hp : p.Valid) : IsUnit B.symp := by
  apply mulVec_injective_iff_isUnit.mp
  intro v w h
  have he := congrArg (fun z ↦ B.cutᵀ *ᵥ z) h
  change B.cutᵀ *ᵥ (B.symp *ᵥ v) = B.cutᵀ *ᵥ (B.symp *ᵥ w) at he
  rw [B.symp_test hp,B.symp_test hp,neg_inj] at he
  exact B.inc_inj (B.unique (B.inc_in _) (B.inc_in _) he)

theorem walk_form (hp : p.Valid) (h : Walk p l p) :
    (product ℝ l)ᵀ * form p * product ℝ l = form p := by
  apply cols_ext
  intro x
  rw [← mulVec_mulVec,← mulVec_mulVec,column_form hp,column_form hp,mulVec_neg,
    mulVec_transpose]
  exact congrArg Neg.neg (height_walk h hp x).symm

theorem symp_down (hp : p.Valid) (h : Mᵀ * form p * M = form p) :
    (B.down M)ᵀ * B.symp * B.down M = B.symp := by
  rw [down,transpose_mul,transpose_mul]
  calc
    _ = B.incᵀ * (Mᵀ * (B.cutᵀ * B.symp * B.cut) * M) * B.inc := by simp only [Matrix.mul_assoc]
    _ = B.symp := by rw [B.factor_symp hp,h]; rfl

end Frame

end Absolute

end PMix.Fixed
