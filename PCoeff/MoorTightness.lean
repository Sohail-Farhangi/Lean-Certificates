module

public import PCoeff.MoorSelect

/-! # Inputs for an unbounded-height volume estimate -/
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


structure Tight (p : Rows (Fin k)) (i j : Fin k) (A : List (Fin k)) (R u : ℝ) (x z : Space k) : Prop where
  unit : 1 ≤ R
  different : i ≠ j
  width : ∀ m, 0 < x m
  tall : ∀ m, 0 < height p z m
  cone : z ∈ Suspend.cone p
  area : 0 < height p z ⬝ᵥ x
  cap : x j ≤ R*x i
  cost : ∀ m ∈ outer i j, height p z m * x m ≤ R*u * (height p z ⬝ᵥ x)
  skirt : ∀ m ∈ outer i j, ¬ InteriorAt p i j m → x m ≤ R*u*x i
  post : ∀ m ∈ outer i j, |z m| ≤ height p z m
  one : |z i| * x i ≤ R * (height p z ⬝ᵥ x)
  two : |z j| * x i ≤ R * (height p z ⬝ᵥ x)
  total : |gather (outer i j) z| * x i ≤ R * (height p z ⬝ᵥ x)
  word : |spanLen A z| * x i ≤ R*u * (height p z ⬝ᵥ x)

def factorAt (p : Rows (Fin k)) (i j : Fin k) (x z : Space k) : Space k :=
  fun m ↦ if m ∈ outer i j then
    let a := height p z m * x i / (height p z ⬝ᵥ x)
    if InteriorAt p i j m then a else max 1 a
  else 1

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
