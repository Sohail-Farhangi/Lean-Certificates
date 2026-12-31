module

public import PCoeff.HingeSeedPoint
public import PCoeff.HingeSpread

/-! # Product volume of one width band -/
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

open Radial
variable {u δ : ℝ}


def band (p : Rows (Fin k)) (i j w : Fin k) (a u d : ℝ) :=
  slab i j w a u ×ˢ (pinch i w (u/a) '' nursery p i j w d)

theorem pinch_inverse (i w : Fin k) (hs : s ≠ 0) (z : Fin k → ℝ) :
    pinch i w s⁻¹ (pinch i w s z) = z := by
  funext m
  rw [pinch_at,pinch_at]
  split <;> simp [inv_mul_cancel_left₀ hs]

theorem band_meas (p : Rows (Fin k)) (i j w : Fin k) (ha : 0 < a) (hu : 0 < u) (d : ℝ) :
    MeasurableSet (band p i j w a u d) := by
  have hs := div_pos hu ha
  apply (slab_meas ..).prod
  have he (E : Set (Fin k → ℝ)) :
      pinch i w (u/a) '' E = pinch i w (u/a)⁻¹ ⁻¹' E := by
    ext z
    constructor
    · rintro ⟨z,hz,rfl⟩
      rwa [mem_preimage,pinch_inverse i w hs.ne']
    intro hz
    exact ⟨_,hz,by simpa only [inv_inv] using pinch_inverse i w (inv_ne_zero hs.ne') z⟩
  rw [he]
  exact (nursery_open ..).measurableSet.preimage
    (pinch i w (u/a)⁻¹).continuous_of_finiteDimensional.measurable

theorem Fan.band_volume (L : Fan p i j w) (hk : 2 ≤ k) (ha : 0 < a) (hu : 0 < u) (d : ℝ) :
    volume (band p i j w a u d) =
      ENNReal.ofReal (u^(k-1)) * volume (nursery p i j w d) := by
  rw [band,Measure.volume_eq_prod,Measure.prod_prod,slab_volume L.apart.2 ha hu,
    pinch_volume L.ne (div_pos hu ha).le,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    mul_assoc,← mul_pow,mul_div_cancel₀ _ ha.ne',← pow_succ',show k-2+1=k-1 by omega]

end Hinge

end Prism
end PMix.Fixed
