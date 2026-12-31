module

public import PMix.ZipUnique

/-! # Two descriptions of the left side of a slit -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Fin.CommRing

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

def Over (B : Board e n) (P : ℝ → ℝ → X) :=
  ∀ i x, x ∈ Ico 0 (B.w i) → ∀ y, P (B.L i + x) (B.r i + y) = P (B.R i + x) y

namespace Over
variable (E : Over B P)
include E

theorem zero (i : Fin (n+1)) (y : ℝ) :
    P (B.L i) (B.r i+y) = P (B.R i) y := by
  simpa only [add_zero] using E i 0 ⟨le_rfl,B.pos i⟩ y

theorem from_lower (i : Fin n) (y : ℝ) :
    B.left P i 0 y = P (B.L (lower i)) (B.low i+y) := by
  rw [Board.left,add_zero,Board.low]
  by_cases hi : i = 0
  · subst i
    rw [lower_zero,Fin.val_last,← B.last,E.zero,B.finish,Fin.castSucc_zero,
      B.start,Fin.val_zero,B.vert.zero,zero_add]
  rw [lower_pos hi,Fin.val_castSucc]

theorem from_upper (i : Fin n) (y : ℝ) :
    B.left P i 0 y = P (B.R i.castSucc) (-B.high i+y) := by
  rw [Board.left,add_zero,← E.zero,B.roof]
  congr 1
  ring

end Over
end PMix.Zip
