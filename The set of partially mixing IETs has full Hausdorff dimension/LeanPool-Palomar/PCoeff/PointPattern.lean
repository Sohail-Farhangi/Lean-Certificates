module

public import PCoeff.PointPrior

/-! # Abstract data for a terminal pair with one narrow suffix -/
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


def small (p : Rows (Fin k)) (i : Fin k) (x z : Space k) (R u : ℝ) (F : Finset (Fin k)) :=
  |gather F z| * x i ≤ R*u * (height p z ⬝ᵥ x)

structure Pattern (p : Rows (Fin k)) (i j : Fin k) (x z Q : Space k) (R u : ℝ)
    (F I : Finset (Fin k)) : Prop where
  valid : p.Valid
  unsplit : ¬ Order.split p
  cone : z ∈ Suspend.cone p
  pivot : 0 < x i
  first : Q i = 1
  last : Q j = 1
  cover : ∀ m ∈ I, height p z m * x i ≤ R*Q m * (height p z ⬝ᵥ x)
  location : ∀ m ∉ I, 1 ≤ Q m
  exterior : I ⊆ outer i j
  across : F ⊆ outer i j
  apart : F ≠ I
  row : Prior p.top j F ∨ Prior p.bottom j F
  left : small p i x z R u F
  right : small p i x z R u I
  residual : ∀ S, S = F ∨ S = I →
    |gather (outer i j \ S) z| * x i ≤ R * (height p z ⬝ᵥ x)

def Extra (p : Rows (Fin k)) (i j : Fin k) (x z Q : Space k) (R u : ℝ)
    (F I : Finset (Fin k)) :=
  F ⊆ I → ∀ n ∈ I \ F, (∀ m ∈ I \ F, Q m ≤ Q n) →
    1 ≤ Q n ∨ (∃ S, j ∈ S ∧ small p i x z R u S) ∨
      ∃ S ⊆ outer i j \ I, S.Nonempty ∧ small p i x z R (Q n) S
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
