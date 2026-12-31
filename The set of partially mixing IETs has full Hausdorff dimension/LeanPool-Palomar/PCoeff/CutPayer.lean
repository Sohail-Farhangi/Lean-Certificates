module

public import PCoeff.CutClip

/-! # Localizing the clipped defect away from two paying labels -/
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


theorem row_payer (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 ≤ z i)
    (ha : a ≤ z i) (ha' : 0 ≤ a) (hd : 0 ≤ d) (hi : d ≤ x i) :
    a*d ≤ billRow x (clipped z a) d := by
  refine le_trans ?_ (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun j ↦ clipped z a j * min (x j) d)
    (fun j _ ↦ mul_nonneg (le_min (hz j) ha') (le_min (hx j).le hd)) (Finset.mem_univ i))
  rw [clipped,min_eq_right ha,min_eq_right hi]

theorem row_extra (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 ≤ z i)
    (ha : a ≤ z i) (ha' : 0 ≤ a) (hd : 0 ≤ d) (hi : d ≤ x i) (he : j ≠ i) :
    a*d + min (z j) a * min (x j) d ≤ billRow x (clipped z a) d := by
  have ht := two_le (fun j ↦ clipped z a j * min (x j) d)
    (fun j ↦ mul_nonneg (le_min (hz j) ha') (le_min (hx j).le hd)) he.symm
  simpa only [clipped,min_eq_right ha,min_eq_right hi,billRow] using ht

end RankBand

end PMix.Fixed
