module

public import PCoeff.DockExp

/-! # The return-block mass lost above a logarithmic cutoff -/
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


open Real

def Exponential (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) (σ : ℝ) :=
  Summable (fun w : Block r A J 1 ↦ exp (σ * roof 1 w) * (roof 1 w * ticket w))

def expMass (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) (σ : ℝ) :=
  ∑' w : Block r A J 1, exp (σ * roof 1 w) * (roof 1 w * ticket w)

variable {σ T R : ℝ}

theorem mass_nn (C : Return.Cut r A J) (σ : ℝ) : 0 ≤ expMass r A J σ :=
  tsum_nonneg fun w ↦ mul_nonneg (exp_pos _).le (mul_nonneg (roof_nn C w) measureReal_nonneg)

theorem exp_trunc {m s t : ℝ} (hσ : 0 < σ) (hm : 0 ≤ m) (hs : 0 ≤ s) (h : s ≤ t)
    (hT : 0 < T) (R : ℝ) :
    (m + R)*s ≤ (T + R)*s + exp (-(σ*T)) * (exp (σ*m) * (m*t)) := by
  rcases le_total m T with h₁|h₁
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) hs)
      (by have := hs.trans h; positivity)
  rw [← mul_assoc,← exp_add]
  have h₂ := one_le_exp_iff.mpr (show 0 ≤ -(σ*T) + σ*m by nlinarith)
  linarith only [mul_nonneg hT.le hs,mul_le_mul_of_nonneg_left h hm,
    le_mul_of_one_le_left (mul_nonneg hm (hs.trans h)) h₂]
theorem exp_weight (C : Return.Cut r A J) (hs : Standard r) (hG : MeasurableSet G)
    (E : Finset (Block r A J 1)) (hσ : 0 < σ) (H : Exponential r A J σ)
    (hT : 0 < T) (hR : 0 < R) :
    ∑ w ∈ E, (roof 1 w + R) * (pairedLaw r A J).real (piece r A J G w) ≤
      (T + R) * (pairedLaw r A J).real G + exp (-(σ*T)) * expMass r A J σ := by
  have := law_one C hs
  let μ := pairedLaw r A J
  have hl (w : Block r A J 1) : μ.real (piece r A J G w) ≤ ticket w :=
    measureReal_mono inter_subset_right
  refine (Finset.sum_le_sum (s:=E) fun w _ ↦
    exp_trunc hσ (roof_nn C w) measureReal_nonneg (hl w) hT R).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (piece_le C hs hG E) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (show Summable _ from H).sum_le_tsum E fun w _ ↦
    mul_nonneg (exp_pos _).le (mul_nonneg (roof_nn C w) measureReal_nonneg)

end Dock
end PMix.Fixed
