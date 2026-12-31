module

public import PCoeff.FogGauge

/-! # Budget for one long coordinate and a transverse ball -/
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


theorem short_power {T R : ℝ} (hk : 1 ≤ k) (hd : 0 < d) (ht : d ≤ T) (hr : 0 ≤ R) :
    (2*T/d+1)*(2*(R*d))^k ≤ 3*(2*R)^k*T*d^(k-1) := by
  have he : 2*T/d+1 ≤ 3*T/d := by
    nth_rw 1 [show (1:ℝ) = d/d by rw [div_self hd.ne']]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  refine (mul_le_mul_of_nonneg_right he (show 0 ≤ (2*(R*d))^k by positivity)).trans_eq ?_
  rw [← mul_assoc (2:ℝ) R d,mul_pow]
  have hm : d^k = d^(k-1)*d := by rw [← pow_succ,Nat.sub_add_cancel hk]
  rw [hm]
  field_simp

end Strand

end Hinge

end Prism
end PMix.Fixed
