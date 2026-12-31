module

public import PCoeff.TrailInflate

/-! # Inverse coordinates in the scaled fan chart -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}


theorem inflate_onto (i j w : Fin k) (ha : 0 < a) (hu : 0 < u) :
    Function.Surjective (inflate i j w a u) := by
  rintro ⟨x,z⟩
  refine ⟨(fun m ↦ x m / ratios j w a u m,pinch i w (a/u) z),?_⟩
  apply Prod.ext
  · change stretch j w a u (fun m ↦ x m / ratios j w a u m) = x
    ext m
    rw [stretch_at,mul_div_cancel₀]
    unfold ratios
    split_ifs <;> positivity
  change pinch i w (u/a) (pinch i w (a/u) z) = z
  rw [← inv_div,pinch_inverse i w (div_pos ha hu).ne']

theorem inflate_back (L : Fan p i j w) (hk : 2 ≤ k) (ha : 0 < a) (hu : 0 < u)
    (E : Set ((Fin k → ℝ) × (Fin k → ℝ))) :
    volume E = ENNReal.ofReal (2*u^(k-1)) * volume (inflate i j w a u ⁻¹' E) := by
  rw [← inflate_volume L hk ha hu,image_preimage_eq _ (inflate_onto i j w ha hu)]

end Strand

end Hinge

end Prism
end PMix.Fixed
