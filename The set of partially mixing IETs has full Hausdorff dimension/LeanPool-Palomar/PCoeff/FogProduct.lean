module

public import PCoeff.FogArea

/-! # Cancellation of the width scale against all suspension coordinates -/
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


variable {R K : ℝ}

theorem cancel_scale (hk : 1 ≤ k) (hd : 0 < d) (R K u : ℝ) :
    (2*(R*d))^k * (K*(1/d)*(u/d)^(k-1)) = (2*R)^k * K * u^(k-1) := by
  rw [← mul_assoc (2:ℝ) R d,mul_pow,div_pow]
  have he : d^k = d^(k-1)*d := by rw [← pow_succ,Nat.sub_add_cancel hk]
  rw [he]
  field_simp

theorem scale_product (hk : 1 ≤ k) (hd : 0 < d) (hr : 0 ≤ R)
    {F : Set (Fin k → ℝ)}
    (h : volume F ≤ ENNReal.ofReal (K*(1/d)*(u/d)^(k-1))) :
    volume ((Metric.closedBall (0 : Fin k → ℝ) (R*d)) ×ˢ F) ≤
      ENNReal.ofReal ((2*R)^k * K * u^(k-1)) := by
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_pi_closedBall _
      (mul_nonneg hr hd.le),Fintype.card_fin,← cancel_scale hk hd]
  rw [ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
  exact mul_le_mul_of_nonneg_left h bot_le

end Strand

end Hinge

end Prism
end PMix.Fixed
