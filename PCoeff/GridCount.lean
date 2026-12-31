module

public import PCoeff.GridVol

/-! # Extracting the codimension-one covering exponent -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]


theorem packing_cost {a Z : ℝ} (ha : 0 ≤ a)
    (h : a * levels (scale r) * (2*scale r)^d ≤ (2*(Z * exp (-r)))^d) :
    a ≤ Z^d * exp (((d:ℝ)-2)*r) := by
  have hb := scale_pos r
  have ht : 0 ≤ a * (2*scale r)^d := by positivity
  apply le_of_mul_le_mul_right _ (show 0 < (2*scale r)^d by positivity)
  calc
    a * (2*scale r)^d ≤ a * (2*scale r)^d * (levels (scale r)*scale r) :=
      le_mul_of_one_le_right ht (rich hb)
    _ = a * levels (scale r) * (2*scale r)^d * scale r := by ring
    _ ≤ (2*(Z * exp (-r)))^d * scale r := mul_le_mul_of_nonneg_right h hb.le
    _ = Z^d * exp (((d:ℝ)-2)*r) * (2*scale r)^d := by
      unfold scale
      rw [mul_pow,mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul]
      have he : exp ((d:ℝ) * -r)*exp (-2*r) =
          exp (((d:ℝ)-2)*r)*exp ((d:ℝ)*(-2*r)) := by
        rw [← exp_add,← exp_add]
        ring_nf
      linarith only [congrArg (fun x : ℝ ↦ 2^d*Z^d*x) he]

theorem Box.count (Q : Box s H C r) (hH : 1 ≤ H) (hC : 0 < C)
    {E : Finset (Space d)} (he : (E : Set _) ⊆ s) (hp : apart (scale r) E) :
    (E.card:ℝ) ≤ size H C ^ d * exp (((d:ℝ)-2)*r) :=
  packing_cost (Nat.cast_nonneg _) (Q.compare hH hC he hp)

end Upper

end Radial

end PMix.Fixed
