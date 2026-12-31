module

public import PCoeff.TrailVolume
public import PCoeff.HazardNarrow

/-! # Volume-preserving reflection in a moving coordinate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}

namespace Span
open Hinge.Strand
variable {φ : (Fin k → ℝ) →ₗ[ℝ] ℝ}

def reflect (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (i : Fin k) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.id - (φ + LinearMap.proj i).smulRight (Pi.single i 1)

theorem read (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (i m : Fin k) (y : Fin k → ℝ) :
    reflect φ i y m = if m = i then -φ y else y m := by
  by_cases h : m = i
  · subst m
    simp [reflect]
  simp [reflect,h]

theorem twice (h : φ (Pi.single i 1) = 1) :
    (reflect φ i).comp (reflect φ i) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  change reflect φ i (reflect φ i y) = y
  have he : φ (reflect φ i y) = -y i := by
    change φ (y - (φ y + y i) • Pi.single i 1) = _
    rw [map_sub,map_smul,h,smul_eq_mul]
    ring
  funext m
  rw [read,read,he,neg_neg]
  split <;> simp_all

theorem preserve (h : φ (Pi.single i 1) = 1) (E : Set (Fin k → ℝ)) :
    volume (reflect φ i '' E) = volume E := by
  have hd := congrArg LinearMap.det (twice h)
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  have he : |LinearMap.det (reflect φ i)| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow,pow_two]
    exact hd
  rw [Measure.addHaar_image_linearMap,he,ENNReal.ofReal_one,one_mul]

end Span
end Hazard
end Prism
end PMix.Fixed
