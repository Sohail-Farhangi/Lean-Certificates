module

public import PCoeff.IntegralList

/-! # Uniform entry bounds control evaluation at nearby endpoints -/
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


theorem dot_bound (hx : ∀ i, |x i| ≤ a) (hy : ∀ i, |y i| ≤ b) :
    |x ⬝ᵥ y| ≤ k * (a*b) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦
      (abs_mul (x i) (y i)).trans_le (mul_le_mul (hx i) (hy i)
        (abs_nonneg _) ((abs_nonneg _).trans (hx i)))

theorem test_bound (hH : ∀ i j, |H i j| ≤ R) (x y : Space k) :
    |y ⬝ᵥ (H *ᵥ x)| ≤ k^2 * R * ‖x‖ * ‖y‖ := by
  have absPi (z : Space k) (i : Fin k) : |z i| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm z i
  exact (dot_bound (absPi y) (fun i ↦ dot_bound (x:=H i) (hH i) (absPi x))).trans_eq (by ring)

end Return

end PMix.Fixed
