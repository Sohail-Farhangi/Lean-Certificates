module

public import PCoeff.LochCell

/-! # Uniform width and suspension bounds within a cell -/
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

variable {N : ℕ} {L : Tags k N}

variable {r₀ : Record k}


theorem across (_hR : 0 < R) (hu : 0 < u)
    (hg : Graded L (scaled S u Q)) (hg' : Graded L (scaled S u v))
    (hv : Window p i j x z v R u) (hq : ∀ m, 0 < Q m) (m) :
    |x m| ≤ widths i j (64*R) u Q m * x i := by
  rw [widths,div_mul_eq_mul_div,le_div_iff₀ (hq m)]
  have he := mul_le_mul_of_nonneg_left (balance hg hg' hu m) (abs_nonneg (x m))
  have hh := hv.horizontal m
  unfold size at hh ⊢
  linarith only [he,hh]

theorem up (hR : 0 < R) (hu : 0 < u)
    (hg : Graded L (scaled S u Q)) (hg' : Graded L (scaled S u v))
    (hv : Window p i j x z v R u) (m) :
    |z m| * x i ≤ depth (64*R) Q m * (height p z ⬝ᵥ x) := by
  apply (hv.vertical m).trans
  apply mul_le_mul_of_nonneg_right _ hv.area.le
  rw [depth]
  linarith only [mul_le_mul_of_nonneg_left (balance hg' hg hu m) hR.le]

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
