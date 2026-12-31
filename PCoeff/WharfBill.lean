module

public import PCoeff.WharfData

/-! # Transferring a volume estimate to the reflected coordinates -/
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

def reflectSet (G : Set (Joint k)) : Set (Joint k) :=
  {a | (a.1,-a.2) ∈ G}

theorem reflectBill (hb : Billed p w G X Y S b) :
    Billed (turn p) w (reflectSet G) X Y S b := by
  obtain ⟨D,hd,ho,⟨P,hp,h₁,h₂⟩,he⟩ := hb
  refine ⟨_,hd,ho,⟨P,hp,h₁,?_⟩,he⟩
  intro x z hg m
  have hh := h₂ x (-z) hg m
  have h' : height p (-z) = height (turn p) z := by
    rw [height_turn]
    exact map_neg (row p) z
  simpa only [h',map_neg,Pi.neg_apply,abs_neg] using hh

theorem reflectLooks (he : Looks p w G R F a) :
    Looks (turn p) w (reflectSet G) R F a := by
  intro x z hg
  have hh := he x (-z) hg
  have h' : height p (-z) = height (turn p) z := by
    rw [height_turn]
    exact map_neg (row p) z
  simpa only [h',map_neg,abs_neg] using hh
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
