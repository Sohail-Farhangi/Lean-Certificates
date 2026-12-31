module

public import PCoeff.PointGrade

/-! # One-sided control of a pair of terminal letters -/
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


structure Sloped (p : Rows (Fin k)) (i j : Fin k) (I : Finset (Fin k))
    (x z : Space k) (R u : ℝ) : Prop where
  unit : 1 ≤ R
  width : ∀ m, 0 < x m
  tall : ∀ m, 0 < height p z m
  area : 0 < height p z ⬝ᵥ x
  cap : x j ≤ R*x i
  spent : ∀ m ∈ outer i j, height p z m * x m ≤ R*u * (height p z ⬝ᵥ x)
  skirt : ∀ m ∈ outer i j, m ∉ I → x m ≤ R*u*x i
  post : ∀ m ∈ outer i j, |z m| ≤ height p z m
  one : |z i| * x i ≤ R * (height p z ⬝ᵥ x)
  two : |z j| * x i ≤ R * (height p z ⬝ᵥ x)
  total : |gather (outer i j) z| * x i ≤ R * (height p z ⬝ᵥ x)
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
