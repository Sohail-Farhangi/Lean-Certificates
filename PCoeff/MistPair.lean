module

public import PCoeff.MistTransfer
public import PCoeff.MistCarry

/-! # Flux identity for the losing row -/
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


def wave (r : Rows (Fin k)) (e : Arrow (Fin k)) (y : Fin k → ℝ) (d : ℝ) (G : Set ℝ) :=
  headMass G (r.losing e.side) y e.loser (d-y e.winner)

theorem Copies.pair (hc : Copies p e x Y d G) (he : Step p e r) (hp : p.Valid)
    (hs : WidthStep e x Y) (hg : MeasurableSet G) (i : Fin k) :
    headMass G (p.losing e.side) x i d =
    headMass G (r.losing e.side) Y i d +
      (if i = e.winner then wave r e Y d G else 0) -
      (if i = e.loser then wave r e Y d G else 0) := by
  have h := he.cuts hp hs
  by_cases hi : i = e.winner
  · subst i
    rw [ite_eq_left rfl,ite_eq_right he.1,sub_zero]
    exact carry h hs he.1 hg d
  rw [ite_eq_right hi,add_zero]
  by_cases hj : i = e.loser
  · subst i
    rw [ite_eq_left rfl]
    exact eq_sub_of_add_eq (hc.release he hp hs hg)
  rw [ite_eq_right hj,sub_zero,headMass_eq,headMass_eq,h.lose _ hj,hs.2.2.2 i hi]

end Strand

end Hinge

end Prism
end PMix.Fixed
