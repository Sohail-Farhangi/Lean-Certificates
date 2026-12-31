module

public import PCoeff.WharfData

/-! # Endpoint heights dominate all low prefix letters -/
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


theorem FrameSize.low (h : FrameSize p i x z R s)
    (ha : 0 ≤ a) (hb : R*a * x i ≤ height p z ⬝ᵥ x)
    (hh : 2 ≤ R*(b*|s|)) : 2*a ≤ b := by
  have hd := h.nonzero
  have hr : 0 < R := by linarith [h.room,Nat.cast_nonneg (α:=ℝ) k]
  apply le_of_mul_le_mul_left _ (mul_pos hr hd)
  linarith only [hb,h.area,hh,mul_le_mul_of_nonneg_left h.short (mul_nonneg hr.le ha)]

theorem grade_lt (h : FrameSize p i x z R s)
    (hm : m ∈ outer i j) (ha : 0 < height p z ⬝ᵥ x)
    (h₁ : grade p i j I x z R m < 1) (hb : 0 ≤ height p z m)
    (hh : 2 ≤ R*(b*|s|)) : 2 * height p z m ≤ b :=
  h.low hb ((grade_price hm ha).trans (mul_le_of_le_one_left ha.le h₁.le)) hh
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
