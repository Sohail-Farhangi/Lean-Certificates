module

public import PCoeff.MistCopies

/-! # The lost prefix is exactly the difference in successful lengths -/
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


theorem Copies.set_eq (hc : Copies p e x Y d G) (he : Step p e r) (hp : p.Valid)
    (hs : WidthStep e x Y) :
    G ∩ off e x Y = (fun a ↦ a + stepShift p e x) ⁻¹'
      (G ∩ (moved r e Y \ reflectedCut r e Y d)) := by
  have h := he.cuts hp hs
  ext a
  have hf := moved_iff (t:=a) h hs he.1
  simp only [mem_inter_iff,mem_preimage,Set.mem_sdiff]
  by_cases ha : a ∈ off e x Y
  · have hh := hf.mp ha
    have hr : a + stepShift p e x ∈ reflectedCut r e Y d ↔
        a < position (p.winning e.side) x e.winner + d :=
      (and_iff_right hh).trans (lower_edge h a d).symm
    rw [hc a ha,hr,not_lt]
    tauto
  exact iff_of_false (fun h ↦ ha h.2) (fun h ↦ ha (hf.mpr h.2.1))

end Strand

end Hinge

end Prism
end PMix.Fixed
