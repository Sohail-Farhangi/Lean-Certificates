module

public import PCoeff.PointSloped

/-! # All vertical bounds for a one-sided condition -/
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


theorem positive (m : Fin k) : 0 < grade p i j I x z R m := by
  unfold grade
  split
  · dsimp only
    split
    · exact div_pos (mul_pos (mul_pos (zero_lt_one.trans_le h.unit) (h.tall m))
        (h.width i)) h.area
    exact zero_lt_one.trans_le (le_max_left ..)
  exact zero_lt_one

theorem depth_bound (hm : m ∈ outer i j) :
    height p z m * x i ≤ cost R * grade p i j I x z R m * (height p z ⬝ᵥ x) := by
  have ha := le_mul_of_one_le_left (h.tall m).le h.unit
  exact (mul_le_mul_of_nonneg_right ha (h.width i).le).trans
    ((grade_price (R:=R) (I:=I) hm h.area).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (h.positive m).le (h.unit.trans (cost_self h.unit))) h.area.le))

theorem post_bound (m : Fin k) :
    |z m| * x i ≤ cost R * grade p i j I x z R m * (height p z ⬝ᵥ x) := by
  by_cases hm : m ∈ outer i j
  · exact (mul_le_mul_of_nonneg_right (h.post _ hm) (h.width i).le).trans (h.depth_bound hm)
  rw [grade,ite_eq_right hm,mul_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right (cost_self h.unit) h.area.le)
  by_cases hi : m = i
  · subst m; exact h.one
  rw [show m = j by simpa [outer,hi] using hm]
  exact h.two

end Sloped
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
