module

public import PCoeff.AbsoluteInclusion

/-! # The quotient projection is a left inverse -/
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


theorem cols_ext {m n : ℕ} {M N : Matrix (Fin m) (Fin n) ℝ}
    (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N := by
  ext i j
  have he := h (Pi.single j 1)
  rw [mulVec_single_one,mulVec_single_one] at he
  exact congrFun he i

def cut : Matrix (Fin B.dim) (Fin k) ℝ := B.incᵀ * LinearMap.toMatrix' B.proj

theorem cut_apply (x : Fin k → ℝ) : B.cut *ᵥ x = B.proj x ᵥ* B.inc := by
  rw [cut,← mulVec_mulVec,LinearMap.toMatrix'_mulVec,mulVec_transpose]

theorem restore (x : Fin k → ℝ) : B.inc *ᵥ (B.cut *ᵥ x) = B.proj x := by
  funext i
  by_cases h : i ∈ B.support
  · obtain ⟨j,rfl⟩ := B.idx_cover h
    rw [B.inc_col,B.cut_apply,B.inc_row]
  exact (B.inc_in _ i h).trans (B.within _ _ h).symm

theorem cut_inc : B.cut * B.inc = 1 := by
  apply cols_ext
  intro x
  rw [← mulVec_mulVec,one_mulVec]
  apply B.inc_inj
  dsimp only
  rw [B.restore,B.fix (B.inc_in x)]

end Frame

end Absolute

end PMix.Fixed
