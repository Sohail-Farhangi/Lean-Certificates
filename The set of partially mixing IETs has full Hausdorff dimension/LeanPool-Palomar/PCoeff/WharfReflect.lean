module

public import PCoeff.WharfBill

/-! # Reflection of a complete two-scale certificate -/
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

variable {m n : Fin k}

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}

namespace Point
variable {B₁ B₂ : List (Fin k)}

open Defect.Riding.Sea.Shoal
variable {D₁ : List (Fin k)}


open Shape

theorem reflectPrice (h : Price p w G X Q R b K u) :
    Price (turn p) w (reflectSet G) X Q R b K u := by
  refine ⟨h.rate,reflectBill h.start,h.cost,h.pos,h.cut,h.small,h.unit,?_⟩
  rintro a ⟨S,hs⟩
  have hh := reflectBill hs
  rw [show reflectSet (reflectSet G) = G by ext a; simp [reflectSet]] at hh
  exact h.high hh.finish

theorem reflectRead (h : Readout p w x z Q R u G K) :
    Readout (turn p) w x (-z) Q R u (reflectSet G) K := by
  constructor
  · intro F he
    exact reflectLooks (h.unit F (by simpa only [Mirror.vertical,map_neg,abs_neg] using he))
  · intro F he
    exact reflectLooks (h.short F (by simpa only [Mirror.vertical,map_neg,abs_neg] using he))
  intro m F he
  exact reflectLooks (h.localize m F (by simpa only [Mirror.vertical,map_neg,abs_neg] using he))

theorem reflectWindow (h : Window (turn p) i j x (-z) Q R u) :
    Window p i j x z Q R u := by
  refine ⟨h.pos,h.pivot,by simpa only [Mirror.vertical] using h.area,h.horizontal,?_,?_⟩
  · intro m
    simpa only [Pi.neg_apply,abs_neg,Mirror.vertical] using h.vertical m
  intro G K X b a hr hp
  exact h.test (reflectRead hr) (reflectPrice hp)
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
