module

public import PCoeff.MistCorrect

/-! # The loser's translated prefix loses exactly the transferred strip -/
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


theorem Copies.lost (hc : Copies p e x Y d G) (he : Step p e r) (hp : p.Valid)
    (hs : WidthStep e x Y) :
    G ∩ frontPart (p.losing e.side) x e.loser d = (fun a ↦ a + stepShift p e x) ⁻¹'
      (G ∩ (frontPart (r.losing e.side) Y e.loser d \ reflectedCut r e Y d)) := by
  have h := he.cuts hp hs
  have hu : piece (p.losing e.side) x e.loser = off e x Y := by rw [piece,h.lose_tail,off]
  ext a
  have hf := Set.ext_iff.mp (hc.set_eq he hp hs) a
  have hh : a < position (p.losing e.side) x e.loser + d ↔
      a + stepShift p e x < position (r.losing e.side) Y e.loser + d := by
    rw [stepShift,h.moved,h.lose_tail]
    constructor <;> intro ha <;> linarith only [ha,h.win_tail]
  unfold frontPart
  rw [hu]
  simp only [moved,mem_inter_iff,mem_preimage,Set.mem_sdiff,mem_Iio] at hf ⊢
  rw [hh]
  tauto

end Strand

end Hinge

end Prism
end PMix.Fixed
