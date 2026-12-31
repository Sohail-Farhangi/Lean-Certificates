module

public import PCoeff.TrailMirror

/-! # Preservation of Lebesgue measure under reading replacement -/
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


theorem flip_volume (h : position A (Pi.single j 1) m = 1) (D : Set (Fin k → ℝ)) :
    volume (flipFlag A m j '' D) = volume D := by
  have hd := congrArg LinearMap.det (flip_twice h)
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  have he : |LinearMap.det (flipFlag A m j)| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow,pow_two]
    exact hd
  rw [Measure.addHaar_image_linearMap,he,ENNReal.ofReal_one,one_mul]

end Strand

end Hinge

end Prism
end PMix.Fixed
