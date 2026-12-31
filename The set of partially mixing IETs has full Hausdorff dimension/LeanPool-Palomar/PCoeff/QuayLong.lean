module

public import PCoeff.QuayCharge

/-! # A broad letter on the losing gap detects the terminal -/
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

namespace Wharf
variable (hwf : Wharf p i j A B C D₁)
include hwf


theorem reverse : Wharf (Shape.turn p) j i C D₁ A B :=
  ⟨Shape.valid_turn hwf.valid,hwf.different.symm,hwf.bot,hwf.top⟩

theorem long (hh : Sloped p i j (outer i j) x z R u) (hc : z ∈ cone p)
    (hu : u ∈ Ioc (0:ℝ) 1) (hp : ¬ Order.split p) (hs : FrameSize p i x z R s)
    (hf : |position p.top z j| * x i ≤ R*u * (height p z ⬝ᵥ x))
    (hl : |s| < 2*spanLen D₁ x) :
    Window p i j x z (grade p i j (outer i j) x z R) (cost R) u := by
  obtain ⟨m,hm,hw⟩ := from_gap i hwf.right.2.2.1 hs.nonzero hl
  obtain ⟨S,hS,hi,_⟩ := hwf.reverse.witness (List.mem_append_left [j] hm)
  refine hwf.charged hh hc hu hp (by rwa [small,hwf.home.sum hwf.valid.1]) hi ?_
  have he' := (hwf.reverse.gap hm).1
  rw [pair_outer] at he'
  rw [small,hS.sum hwf.valid.2.1]
  have h₁ : |position p.bottom z m| ≤ height p z m := (prefix_le hc m).2
  have hr := zero_le_one.trans hh.unit
  have ht := mul_le_mul_of_nonneg_right hw (hh.width i).le
  have he : x i ≤ R * x m := by
    apply le_of_mul_le_mul_left _ hs.nonzero
    linarith only [ht,mul_le_mul_of_nonneg_right hs.cap (hh.width m).le]
  apply le_trans (mul_le_mul_of_nonneg_right h₁ (hh.width i).le)
  have h₀ := mul_le_mul_of_nonneg_left he (hh.tall m).le
  rw [cost]
  linarith only [h₀,mul_le_mul_of_nonneg_left (hh.spent _ he') hr,
    mul_nonneg (mul_nonneg (sq_nonneg R) hu.1.le) hh.area.le]

end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
