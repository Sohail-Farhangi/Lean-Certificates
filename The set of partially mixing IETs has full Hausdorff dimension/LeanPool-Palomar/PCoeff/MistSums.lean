module

public import PCoeff.MistPair
public import PCoeff.MistStill

/-! # Conservation of the two masses under a primitive cut -/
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


def heads (G : Set ℝ) (A : List (Fin k)) (x : Fin k → ℝ) (d : ℝ) :=
  ∑ i, headMass G A x i d

theorem Copies.sums (hc : Copies p e x Y d G) (he : Step p e r) (hp : p.Valid)
    (hs : WidthStep e x Y) (hg : MeasurableSet G) :
    heads G p.top x d = heads G r.top Y d ∧ heads G p.bottom x d = heads G r.bottom Y d := by
  have ha : heads G (p.winning e.side) x d = heads G (r.winning e.side) Y d :=
    Finset.sum_congr rfl fun i _ ↦ hc.still (he.cuts hp hs) hs i
  have hb : heads G (p.losing e.side) x d = heads G (r.losing e.side) Y d := by
    simp only [heads,hc.pair he hp hs hg,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp
  cases H : e.side
  · rw [H] at ha hb
    exact ⟨ha,hb⟩
  rw [H] at ha hb
  exact ⟨hb,ha⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
