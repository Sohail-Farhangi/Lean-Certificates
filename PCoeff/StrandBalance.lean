module

public import PCoeff.StrandScale

/-! # Invariance of the two orientations under separate dilations -/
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


theorem cheap_scale (hs : 0 < s) (ht : 0 < t) (p : Rows (Fin k)) (w : Fin k)
    (x z : Fin k → ℝ) (u : ℝ) : Cheap p w (s • x) (t • z) u ↔ Cheap p w x z u := by
  have hj : p.jump (s • x) w = s * p.jump x w := by
    rw [Rows.jump,Rows.jump,position_smul,position_smul,mul_sub]
  have hh : (0 ≤ t * ∑ j, z j) ↔ (0 ≤ ∑ j, z j) := mul_nonneg_iff_of_pos_left ht
  simp only [Cheap,hh,hj,abs_mul,abs_of_pos hs,Pi.smul_apply,smul_eq_mul,
    mul_left_comm (2:ℝ) s,mul_lt_mul_iff_right₀ hs,burden_scale hs,← Finset.mul_sum,
    area_scale,mul_left_comm u (s*t),mul_le_mul_iff_right₀ (mul_pos hs ht)]

theorem discount_scale (hs : 0 < s) (ht : 0 < t) (p : Rows (Fin k)) (w : Fin k)
    (x z : Fin k → ℝ) (u : ℝ) : Discount p w (s • x) (t • z) u ↔ Discount p w x z u := by
  rw [Discount,Discount,← smul_neg,cheap_scale hs ht,cheap_scale hs ht]

end Strand

end Hinge

end Prism
end PMix.Fixed
