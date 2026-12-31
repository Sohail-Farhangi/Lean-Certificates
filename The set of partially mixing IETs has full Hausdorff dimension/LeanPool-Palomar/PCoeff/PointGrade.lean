module

public import PCoeff.PointPattern
public import PCoeff.MoorTightness

/-! # The natural scale on a terminal prefix -/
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


def grade (p : Rows (Fin k)) (i j : Fin k) (I : Finset (Fin k)) (x z : Space k)
    (R : ℝ) (m : Fin k) :=
  if m ∈ outer i j then
    let a := R * height p z m * x i / (height p z ⬝ᵥ x)
    if m ∈ I then a else max 1 a
  else 1

def cost (R : ℝ) := 4 * R^2

theorem cost_big (hR : 1 ≤ R) : 2*R ≤ cost R := by
  unfold cost
  nlinarith

theorem cost_self (hR : 1 ≤ R) : R ≤ cost R :=
  (le_mul_of_one_le_left (zero_le_one.trans hR) one_le_two).trans (cost_big hR)

theorem grade_one (hm : m ∉ I) : 1 ≤ grade p i j I x z R m := by
  unfold grade
  split
  · dsimp only
    exact le_max_left ..
  exact le_rfl

theorem grade_price (hm : m ∈ outer i j) (hc : 0 < height p z ⬝ᵥ x) :
    R*height p z m * x i ≤ grade p i j I x z R m * (height p z ⬝ᵥ x) := by
  rw [← div_le_iff₀ hc,grade,ite_eq_left hm]
  dsimp only
  split
  · exact le_rfl
  exact le_max_right ..
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
