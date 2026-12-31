module

public import PCoeff.CutHead

/-! # Total head change and its reflected counterpart -/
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


theorem win_change (h : Cuts p q e x y) (hw : WidthStep e x y) (hg : MeasurableSet G)
    (d : ℝ) :
    heads G (p.winning e.side) x d =
      heads G (q.winning e.side) y d + share G (stump p e x y d) := by
  rw [heads,heads,← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,Finset.sum_eq_single e.winner]
  · rw [head_split h hw hg,add_sub_cancel_left]
  · intro j _ hj
    rw [headMass_eq,headMass_eq,h.win,hw.2.2.2 _ hj,sub_self]
  simp

theorem reflect_eq (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (f : Fin k → ℝ) (s : ℝ) :
    good p x f s ∩ (off e x y \ stump p e x y |s|) =
      (fun t ↦ t + stepShift p e x) ⁻¹'
        (good p x f s ∩ (moved q e y \ reflectedCut q e y |s|)) := by
  have hc := he.cuts hp hw
  ext t
  simp only [stump,reflectedCut,frontPart,mem_inter_iff,Set.mem_sdiff,mem_preimage,
    mem_Iio,lower_edge hc,← moved_iff hc hw he.1,← show moved q e y =
      piece (q.losing e.side) y e.loser by rfl]
  by_cases ht : t ∈ off e x y
  · simp only [ht,true_and,not_lt]
    exact and_congr_left fun hh ↦ switched_after hp hc hw ht
      ((not_lt.mp (mt (lower_edge hc _ _).mp (not_lt.mpr hh))))
  simp [ht]

end RankBand

end PMix.Fixed
