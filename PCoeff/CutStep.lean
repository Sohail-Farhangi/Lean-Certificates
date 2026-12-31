module

public import PCoeff.CutShare
public import PCoeff.CutRim

/-! # Successful boundary length decreases along induction -/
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


theorem good_step (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (ha : a ∈ base y) :
    a ∈ good p x (e.matrix ℝ *ᵥ f) s ↔ a ∈ good q y f s := by
  have hh : Widths [e] x y := ⟨y,hw,(he.width_iff.mp hw).1,rfl⟩
  simpa [product] using common (v:=f) (s:=s) (.cons he (.nil _)) hp hh ha

theorem rim_step (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (f : Fin k → ℝ) (s : ℝ) :
    rim p x (e.matrix ℝ *ᵥ f) s = rim q y f s +
      share (good p x (e.matrix ℝ *ᵥ f) s) (stump p e x y |s|) := by
  have hy := (he.width_iff.mp hw).1
  have hq := he.valid hp
  rw [rim_win hp hw.1 _ _ e.side,rim_win hq hy _ _ e.side,
    win_change (he.cuts hp hw) hw (meas_good ..)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ left_congr (fun t ht ↦ good_step he hp hw ?_) _
  cases hs : e.side with
  | top =>
    rw [hs] at ht
    exact piece_subset_base hq.1 (fun j ↦ (hq.2.2 j).1) hy i ht
  | bottom =>
    rw [hs] at ht
    exact piece_subset_base hq.2.1 (fun j ↦ (hq.2.2 j).2) hy i ht

end RankBand

end PMix.Fixed
