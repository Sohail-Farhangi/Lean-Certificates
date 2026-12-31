module

public import PCoeff.MistSet

/-! # The exact length removed in a backward step -/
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


theorem Copies.amount (hc : Copies p e x Y d G) (he : Step p e r) (hp : p.Valid)
    (hs : WidthStep e x Y) (hg : MeasurableSet G) :
    share G (off e x Y) + headMass G (r.losing e.side) Y e.loser (d-Y e.winner) =
      share G (moved r e Y) := by
  let U := G ∩ (moved r e Y \ reflectedCut r e Y d)
  let V := G ∩ reflectedCut r e Y d
  have h₁ : Disjoint U V := Set.disjoint_left.mpr fun _ h h' ↦ h.2.2 h'.2
  have h₂ : U ∪ V = G ∩ moved r e Y := by
    rw [show U ∪ V = G ∩ ((moved r e Y \ reflectedCut r e Y d) ∪ reflectedCut r e Y d)
      by rw [Set.inter_union_distrib_left],Set.sdiff_union_of_subset]
    exact fun _ h ↦ h.1
  have h₃ : volume (U ∪ V) ≠ ∞ := by rw [h₂]; exact piece_finite G e.loser _ Y
  have ha : share G (off e x Y) = volume.real U := by
    rw [share,hc.set_eq he hp hs,measureReal_def,measure_preimage_add_right]
    rfl
  rw [ha]
  change volume.real U + volume.real V = _
  rw [← measureReal_union h₁ (hg.inter (front_meas ..))
    (measure_ne_top_of_subset subset_union_left h₃)
    (measure_ne_top_of_subset subset_union_right h₃),h₂]
  rfl

end Strand

end Hinge

end Prism
end PMix.Fixed
