module

public import PCoeff.PointGrade

/-! # Budget for differences of two nested subsets -/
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


theorem remainder (hh : F ⊆ I)
    (hx : 0 ≤ x i) (ha : 0 ≤ height p z ⬝ᵥ x)
    (hs : small p i x z R a I) (ht : small p i x z R t F)
    (hb : R*a + R*t ≤ cost R * b) : small p i x z (cost R) b (I \ F) := by
  have he : gather (I \ F) z = gather I z - gather F z := by
    rw [gather_at,gather_at,gather_at]
    exact eq_sub_of_add_eq (Finset.sum_sdiff hh)
  unfold small at *
  rw [he]
  have hw := mul_le_mul_of_nonneg_right (abs_sub (gather I z) (gather F z)) hx
  linarith only [hw,hs,ht,mul_le_mul_of_nonneg_right hb ha]

theorem larger (hr : 1 ≤ R) (hu : 0 ≤ u) (ha : 0 ≤ height p z ⬝ᵥ x)
    (hh : small p i x z R u I) : small p i x z (cost R) u I :=
  le_trans hh (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_self hr) hu) ha)
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
