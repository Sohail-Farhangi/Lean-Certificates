module

public import PCoeff.RankRival
public import PCoeff.MistCorrect

/-! # The part of the head removed at a single cut -/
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


def stump (p : Rows (Fin k)) (e : Arrow (Fin k)) (x y : Fin k → ℝ) (d : ℝ) :=
  off e x y ∩ Iio (position (p.winning e.side) x e.winner + d)

theorem stump_meas (p : Rows (Fin k)) (e : Arrow (Fin k)) (x y : Fin k → ℝ) (d : ℝ) :
    MeasurableSet (stump p e x y d) := measurableSet_Ico.inter measurableSet_Iio

theorem head_split (h : Cuts p q e x y) (hw : WidthStep e x y) (hg : MeasurableSet G)
    (d : ℝ) :
    headMass G (p.winning e.side) x e.winner d =
      headMass G (q.winning e.side) y e.winner d + share G (stump p e x y d) := by
  have he : frontPart (p.winning e.side) x e.winner d =
      frontPart (q.winning e.side) y e.winner d ∪ stump p e x y d := by
    rw [frontPart,frontPart,stump,split_win h hw,h.win,Set.union_inter_distrib_right]
  have hd : Disjoint (G ∩ frontPart (q.winning e.side) y e.winner d)
      (G ∩ stump p e x y d) := by
    rw [Set.disjoint_left]
    intro a ha hb
    have hh := ha.2.1.2
    rw [h.win, h.win_tail] at hh
    exact hh.not_ge hb.2.1.1
  have hf : volume (G ∩ frontPart (p.winning e.side) x e.winner d) ≠ ∞ :=
    measure_ne_top_of_subset (Set.inter_subset_inter (Set.Subset.refl G) Set.inter_subset_left)
      (piece_finite G e.winner _ x)
  rw [he,Set.inter_union_distrib_left] at hf
  rw [headMass,headMass,share,he,Set.inter_union_distrib_left,
    measureReal_union hd (hg.inter (stump_meas ..))
    (measure_ne_top_of_subset subset_union_left hf)
    (measure_ne_top_of_subset subset_union_right hf)]
  rfl

end RankBand

end PMix.Fixed
