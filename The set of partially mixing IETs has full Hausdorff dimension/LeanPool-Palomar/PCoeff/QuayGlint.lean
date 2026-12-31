module

public import PCoeff.QuayLong

/-! # Auxiliary chart preserving the top row and an initial bottom segment -/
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


structure Glint (p q : Rows (Fin k)) (i j : Fin k) (C : List (Fin k))
    (x z y v : Space k) (R s u : ℝ) : Prop where
  valid : q.Valid
  top : q.top = p.top
  bot : ∃ W, q.bottom = C++W
  probe : Gully.Check q y v s u
  cone : v ∈ Suspend.cone q
  first : |s| ≤ y i
  last : |s| ≤ y j
  tall : 2 ≤ R * (height q v i * |s|)
  tall' : 2 ≤ R * (height q v j * |s|)
  same : ∀ m, m ≠ i → y m = x m
  same' : ∀ m, m ≠ i → v m = z m
  sameH : ∀ m ∈ C.toFinset, height q v m = height p z m
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
