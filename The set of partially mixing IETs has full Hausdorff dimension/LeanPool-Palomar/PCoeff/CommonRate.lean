module

public import PCoeff.IntegralList

/-! # A common exponential scale for three shrinking bounds -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Band
variable {i j : Fin k} {t : ℝ}

open Pressure.Gauge
variable {H : Matrix (Fin k) (Fin k) ℝ}

variable {X : Type} (W : ℝ → Window (Gaps r A J) X) {b B t' : ℝ} {j₀ : ℕ}

variable {D u β R h : ℝ}


theorem budget_factor (hD : 1 ≤ D) (hB : 1 ≤ B) (hR : 0 ≤ R) :
    budget D R * B ≤ budget (D*B) R := by
  rw [Pressure.budget,Pressure.budget,mul_right_comm D]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans hD) hB) hR))
    (mul_nonneg (zero_le_one.trans hD) (zero_le_one.trans hB))

theorem rate_le (h : β*2 ≤ a) (n : ℕ) :
    exp (-a*n) ≤ exp (-(β*n))^2 := by
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]

theorem diam_rate {G : Gauge X} (P : Plane G k) (h : β*2 ≤ P.a)
    (w : Word X n) (hx : x ∈ P.tile w) (hy : y ∈ P.tile w) :
    ‖x-y‖ ≤ P.D*exp (-(β*n))^2 :=
  (P.diameter w _ hx _ hy).trans (mul_le_mul_of_nonneg_left (rate_le h n) P.bound)

end Return

end PMix.Fixed
