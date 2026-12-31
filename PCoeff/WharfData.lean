module

public import PCoeff.PointWindow
public import PCoeff.GullyAlternatives

/-! # Elementary data at a terminal pair -/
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


structure Wharf (p : Rows (Fin k)) (i j : Fin k)
    (A B C D₁ : List (Fin k)) : Prop where
  valid : p.Valid
  different : i ≠ j
  top : p.top = A++(j::B)++[i]
  bot : p.bottom = C++(i::D₁)++[j]

structure Echo (p : Rows (Fin k)) (i j : Fin k) (I : Finset (Fin k))
    (x z y v : Space k) (R s u : ℝ) : Prop where
  probe : Gully.Check p y v s u
  cone : v ∈ Suspend.cone p
  first : |s| ≤ y i
  last : |s| ≤ y j
  tall : 2 ≤ R * (height p v i * |s|)
  tall' : 2 ≤ R * (height p v j * |s|)
  same : ∀ m, m ≠ i → y m = x m
  same' : ∀ m, m ≠ i → v m = z m
  sameH : ∀ m ∈ I, height p v m = height p z m

structure FrameSize (p : Rows (Fin k)) (i : Fin k) (x z : Space k) (R s : ℝ) : Prop where
  nonzero : 0 < |s|
  short : |s| ≤ x i
  cap : 2*k*x i ≤ R*|s|
  wide : x i ≤ R*|s|
  base : 1 ≤ R*(height p z ⬝ᵥ x)
  area : height p z ⬝ᵥ x ≤ 1
  room : k+2 ≤ R
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
