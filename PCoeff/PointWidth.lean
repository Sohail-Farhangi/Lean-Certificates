module

public import PCoeff.PointSloped

/-! # All horizontal bounds for a one-sided condition -/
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

namespace Sloped
variable (h : Sloped p i j I x z R u)
include h


theorem width_bound (hu : 0 ≤ u) (m : Fin k) :
    |x m| * grade p i j I x z R m ≤ size (outer i j) (cost R) u m * x i := by
  have hr := zero_le_one.trans h.unit
  rw [abs_of_pos (h.width m),grade,size]
  by_cases hm : m ∈ outer i j
  · simp only [ite_eq_left hm]
    have he : x m * (R * height p z m * x i / (height p z ⬝ᵥ x)) ≤ cost R*u*x i := by
      rw [← mul_div_assoc,div_le_iff₀ h.area]
      have hz := mul_le_mul_of_nonneg_right (h.spent _ hm) (mul_nonneg hr (h.width i).le)
      simp only [cost]
      linarith only [hz,mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg R) hu)
        (h.width i).le) h.area.le]
    split
    · exact he
    next hv =>
      rw [mul_max_of_nonneg _ _ (h.width m).le,mul_one]
      exact max_le ((h.skirt _ hm hv).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (cost_self h.unit) hu) (h.width i).le)) he
  rw [ite_eq_right hm,ite_eq_right hm,mul_one,mul_one]
  by_cases h₀ : m = i
  · subst m
    exact le_mul_of_one_le_left (h.width i).le (h.unit.trans (cost_self h.unit))
  rw [show m = j by simpa [outer,h₀] using hm]
  exact h.cap.trans (mul_le_mul_of_nonneg_right (cost_self h.unit) (h.width i).le)

end Sloped
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
