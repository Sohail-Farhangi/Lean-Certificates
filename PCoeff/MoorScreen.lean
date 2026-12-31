module

public import PCoeff.MoorGain
public import PCoeff.MoorWord

/-! # Projection tests at each exterior label -/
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

variable {N : ℕ} {L : Tags k N}


structure Screen (k : ℕ) where
  i : Fin k
  j : Fin k
  ne : i ≠ j
  first : Fin k → ProbeSpace k
  last : Fin k → ProbeSpace k
  core₁ : ∀ m, first m (Pi.single i 1) = 1
  core₂ : ∀ m, last m (Pi.single j 1) = 1
  skip₁ : ∀ m, Free (first m) {j}
  skip₂ : ∀ m, Free (last m) {i}

namespace Screen
variable (B₀ : Screen k)

structure Profile (B₀ : Screen k) (p : Rows (Fin k)) (A : List (Fin k)) (R u : ℝ) (v x z : Space k) : Prop where
  pos : ∀ m, 0 < v m
  pivot : 0 < x B₀.i
  area : 0 < height p z ⬝ᵥ x
  left : v B₀.i = 1
  right : v B₀.j = 1
  horizontal : ∀ m, |x m| * v m ≤ size (outer B₀.i B₀.j) R u m * x B₀.i
  vertical : ∀ m, |z m| * x B₀.i ≤ R * v m * (height p z ⬝ᵥ x)
  axis₁ : ∀ m, |B₀.first m z| * x B₀.i ≤ R * v m * (height p z ⬝ᵥ x)
  axis₂ : ∀ m, |B₀.last m z| * x B₀.i ≤ R * v m * (height p z ⬝ᵥ x)
  total : |gather (outer B₀.i B₀.j) z| * x B₀.i ≤ R * (height p z ⬝ᵥ x)
  word : |read A z| * x B₀.i ≤ R*u * (height p z ⬝ᵥ x)

def cell (p : Rows (Fin k)) (A : List (Fin k)) (R u : ℝ) (L : Tags k N) :=
  {a : Joint k | ∃ v, Graded L v ∧ B₀.Profile p A R u v a.1 a.2}

end Screen

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
