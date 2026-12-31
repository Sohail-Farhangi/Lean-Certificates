module

public import PCoeff.PlumeReflect

/-! # Absolute determinant of a measurement reflection -/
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

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
variable {D : ProbeSpace k}


theorem reflect_det (hd : D (Pi.single j 1) = 1) :
    |LinearMap.det (reflect j D)| = 1 := by
  have hh := congrArg LinearMap.det (involution hd)
  rw [LinearMap.det_comp,LinearMap.det_id] at hh
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow,pow_two]
  exact hh

theorem reflect_volume (hd : D (Pi.single j 1) = 1) (G : Set (Fin k → ℝ)) :
    volume (reflect j D '' G) = volume G := by
  rw [Measure.addHaar_image_linearMap,reflect_det hd,ENNReal.ofReal_one,one_mul]

def gather (S : Finset (Fin k)) : ProbeSpace k :=
  ∑ m ∈ S, LinearMap.proj m

theorem gather_at (S : Finset (Fin k)) (z : Fin k → ℝ) :
    gather S z = ∑ m ∈ S, z m := by simp [gather,LinearMap.sum_apply]

theorem gather_single (S : Finset (Fin k)) (m : Fin k) :
    gather S (Pi.single m 1) = if m ∈ S then 1 else 0 := by
  simp [gather_at,Pi.single_apply]

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
