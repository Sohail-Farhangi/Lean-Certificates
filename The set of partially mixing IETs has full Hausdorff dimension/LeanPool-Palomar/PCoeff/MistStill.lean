module

public import PCoeff.MistCorrect

/-! # Early mass does not change in the winning row -/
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


theorem Copies.still (hc : Copies p e x Y d G) (h : Cuts p r e x Y) (hs : WidthStep e x Y)
    (i : Fin k) :
    headMass G (p.winning e.side) x i d = headMass G (r.winning e.side) Y i d := by
  by_cases hi : i = e.winner
  · subst i
    unfold headMass share frontPart
    rw [split_win h hs,h.win]
    congr 1
    ext a
    simp only [mem_inter_iff,mem_union,mem_Iio]
    exact ⟨fun ha ↦ ⟨ha.1,ha.2.1.resolve_right (fun h' ↦
      (not_lt.mpr ((hc a h').mp ha.1).1) ha.2.2),ha.2.2⟩,
      fun ha ↦ ⟨ha.1,Or.inl ha.2.1,ha.2.2⟩⟩
  rw [headMass_eq,headMass_eq,h.win,hs.2.2.2 i hi]

theorem still_other (h : Cuts p r e x Y) (hs : WidthStep e x Y)
    (hi : i ≠ e.winner) (hi' : i ≠ e.loser) :
    headMass G (p.losing e.side) x i d = headMass G (r.losing e.side) Y i d := by
  rw [headMass_eq,headMass_eq,h.lose _ hi',hs.2.2.2 i hi]

end Strand

end Hinge

end Prism
end PMix.Fixed
