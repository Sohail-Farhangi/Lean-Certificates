module

public import PCoeff.BankCredit

/-! # After a wide loss the new reserve is funded by the step -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


theorem credit_restored (he : Step p e q) (hp : p.Valid) (hd : 0 < D)
    (hx : WidthStep e x y) (hg : g = h ᵥ* e.matrix ℝ)
    (hh : 0 < h e.winner) (hw : D < y e.winner) (hl : D < x e.loser) :
    credit D q y g e.winner ≤ purse D T y g - purse D T x h := by
  obtain ⟨U,_,_,hf⟩ := faces he
  have hy := (he.width_iff.mp hx).1
  have hq := he.valid hp
  have hn : ¬ thin D y (e.loser::U) := by
    intro h
    exact hl.not_ge ((hx.2.2.2 _ he.1.symm) ▸ h _ List.mem_cons_self)
  rw [credit_suffix hf hq hy hw,ite_eq_right hn,← hf.tails_eq hw,hg,
    Pairs.apply_row,Pairs.move,ite_eq_right he.1,refill he.1 hx rfl hw hl]
  exact mul_le_mul_of_nonneg_right
    ((tails_le hq hd y).trans (by linarith only [hd])) hh.le

end Bank

end Traverse
end PMix.Fixed
