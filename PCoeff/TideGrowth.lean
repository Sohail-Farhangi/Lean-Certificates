module

public import PCoeff.CutBill
public import PCoeff.PrismTwist

/-! # Growth of the weighted boundary strips in a single induction step -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism


def spill (a b d : ℝ) := min a d + min b d - min (a+b) d

theorem transfer (he : Step p e q) (hp : p.Valid) (hx : WidthStep e x y)
    (z : Fin k → ℝ) (d : ℝ) :
    minimumBill q y z d - minimumBill p x (e.matrix ℝ *ᵥ z) d =
      height p (e.matrix ℝ *ᵥ z) e.winner * spill (y e.winner) (x e.loser) d := by
  have hg := height_step (signed he hp z)
  rw [minimumBill,minimumBill,← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ e.winner)]
  have hl : e.loser ∈ Finset.univ.erase e.winner :=
    Finset.mem_erase.mpr ⟨he.1.symm,Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hl]
  have hn (i) (hi : i ∈ (Finset.univ.erase e.winner).erase e.loser) :
      height q z i * min (y i) d - height p (e.matrix ℝ *ᵥ z) i * min (x i) d = 0 := by
    obtain ⟨ha,hb⟩ := Finset.mem_erase.mp hi
    rw [hx.2.2.2 i (Finset.mem_erase.mp hb).1,hg,Pairs.apply_row,Pairs.move,ite_eq_right ha,sub_self]
  rw [Finset.sum_eq_zero hn,add_zero,hx.2.2.1,hx.2.2.2 _ he.1.symm,hg]
  simp only [Pairs.apply_row,Pairs.move,ite_eq_right he.1,ite_true,spill,sub_add_cancel]
  ring

end Tide
end RankBand
end PMix.Fixed
