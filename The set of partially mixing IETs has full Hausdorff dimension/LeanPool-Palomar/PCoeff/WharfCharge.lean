module

public import PCoeff.WharfLow

/-! # Two estimates for the short-gap test -/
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


theorem FrameSize.charge (hs : FrameSize p i x z R s)
    (hr : 0 ≤ R) (hu : 0 < u) (ha : |a| ≤ 4*u/|s|) :
    |a| * x i ≤ cost R*u*(height p z ⬝ᵥ x) := by
  have hh := (le_div_iff₀ hs.nonzero).mp ha
  have h₁ := mul_le_mul_of_nonneg_left hs.wide (abs_nonneg a)
  rw [cost]
  linarith only [h₁,mul_le_mul_of_nonneg_right hh hr,
    mul_le_mul_of_nonneg_left hs.base (mul_nonneg hr hu.le)]

theorem FrameSize.extra (hs : FrameSize p i x z R s) (hh : Sloped p i j I x z R u)
    (hn : n ∈ outer i j) (he : |gather S z| ≤ 2 * height p z n + k * height p z n) :
    small p i x z (cost R) (grade p i j I x z R n) S := by
  have h₁ : |gather S z| ≤ R*height p z n := by
    linarith only [he,mul_le_mul_of_nonneg_right hs.room (hh.tall n).le]
  exact le_trans (mul_le_mul_of_nonneg_right h₁ (hh.width i).le)
    ((grade_price (I:=I) hn hh.area).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (hh.positive n).le (hh.unit.trans (cost_self hh.unit))) hh.area.le))
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
