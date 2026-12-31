module

public import PCoeff.DockMoment

/-! # An elementary truncation inequality for the roof -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}


theorem truncation {m s t R : ℝ} (n : ℕ) (hm : 0 ≤ m) (hs : 0 ≤ s) (h : s ≤ t)
    (hR : 0 < R) :
    m*s ≤ R*s + R⁻¹^n * (m^(n+1)*t) := by
  rcases le_total m R with h₁|h₁
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h₁ hs)
      (by have := hs.trans h; positivity)
  have h₂ := one_le_pow₀ (show 1 ≤ R⁻¹ * m by rwa [one_le_inv_mul₀ hR]) (n:=n)
  refine le_add_of_nonneg_of_le (mul_nonneg hR.le hs) ?_
  rw [pow_succ,mul_assoc (m^n),← mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_left h hm).trans
    (le_mul_of_one_le_left (mul_nonneg hm (hs.trans h)) h₂)

def moment (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) (n : ℕ) :=
  ∑' w : Block r A J 1, roof 1 w ^ n * ticket w

theorem moment_nn (C : Return.Cut r A J) (n : ℕ) : 0 ≤ moment r A J n :=
  tsum_nonneg fun w ↦ mul_nonneg (pow_nonneg (roof_nn C w) _) measureReal_nonneg

end Dock
end PMix.Fixed
