module

public import PCoeff.MistCopies

/-! # A losing-row winner acquires the early mass of its new neighbor -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}


theorem carry (h : Cuts p r e x Y) (hw : WidthStep e x Y) (he : e.winner ≠ e.loser) (hg : MeasurableSet G)
    (d : ℝ) :
    headMass G (p.losing e.side) x e.winner d =
      headMass G (r.losing e.side) Y e.winner d +
      headMass G (r.losing e.side) Y e.loser (d-Y e.winner) := by
  let U := frontPart (r.losing e.side) Y e.winner d
  let V := reflectedCut r e Y d
  have hv : U ∪ V = frontPart (p.losing e.side) x e.winner d := by
    unfold U V reflectedCut frontPart
    rw [split_lose h hw he, h.lose _ he,h.moved,Set.union_inter_distrib_right]
    rw [show position (p.losing e.side) x e.winner + Y e.winner + (d-Y e.winner) =
      position (p.losing e.side) x e.winner + d by ring]
    rfl
  have hd : Disjoint U V := Set.disjoint_left.mpr fun _ hu hv ↦ by
    have hr := hv.1.1
    rw [h.moved,← h.lose _ he] at hr
    exact (not_lt.mpr hr) hu.1.2
  change share G _ = share G U + share G V
  rw [← hv]
  unfold share
  rw [Set.inter_union_distrib_left]
  have hf : volume (G ∩ U ∪ G ∩ V) ≠ ∞ := by
    rw [← Set.inter_union_distrib_left,hv]
    exact measure_ne_top_of_subset (Set.inter_subset_inter_right G Set.inter_subset_left)
      (piece_finite G e.winner (p.losing e.side) x)
  exact measureReal_union (hd.mono inter_subset_right inter_subset_right)
    (hg.inter (front_meas ..)) (measure_ne_top_of_subset subset_union_left hf)
    (measure_ne_top_of_subset subset_union_right hf)

end Strand

end Hinge

end Prism
end PMix.Fixed
