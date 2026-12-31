module

public import PCoeff.TideSpill

/-! # The weighted boundary contribution is nondecreasing along induction -/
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


theorem spill_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    0 ≤ spill a b d := by
  rcases le_total (a+b) d with h|h
  · exact (spill_short ha hb h).ge
  rw [spill_long h]
  exact le_min (le_min ha hb) (le_min hd (sub_nonneg.mpr h))

theorem grows (he : Step p e q) (hp : p.Valid) (hx : WidthStep e x y)
    (hz : e.matrix ℝ *ᵥ z ∈ cone p) (hd : 0 ≤ d) :
    minimumBill p x (e.matrix ℝ *ᵥ z) d ≤ minimumBill q y z d := by
  rw [← sub_nonneg,transfer he hp hx]
  exact mul_nonneg (height_nn hz _) (spill_nn
    (((he.width_iff.mp hx).1 _).le) (hx.1 _).le hd)

theorem stays (he : Step p e q) (hp : p.Valid) (hx : WidthStep e x y)
    (h : x e.winner ≤ d) (z : Fin k → ℝ) :
    minimumBill q y z d = minimumBill p x (e.matrix ℝ *ᵥ z) d := by
  rw [← sub_eq_zero,transfer he hp hx,spill_short (((he.width_iff.mp hx).1 _).le)
    (hx.1 _).le (by rwa [hx.2.2.1,sub_add_cancel]),mul_zero]

end Tide
end RankBand
end PMix.Fixed
