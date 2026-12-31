module

public import PCoeff.ExactList
public import PCoeff.CountBudget
public import PCoeff.Skew

/-! # Expanding the coefficient budget also covers the inverse matrix -/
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


def IntegralBand :=
  ∃ D β : ℝ, 1 ≤ D ∧ 0 < β ∧ ∃ j₀ : ℕ, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j ≥ j₀,
    ∀ (c : Block r A J 1) (w v : Block r A J j),
      w ∈ fibre (recut ((W u).bad j)) c v →
      ExactForm r u c w v (budget D (roof 1 c)) (exp (-(β*j)))

theorem exact_grow {c : Block r A J 1} {w v : Block r A J n}
    (h : ExactForm r u c w v D t) (hu : 0 < u) (hd : D ≤ B) :
    ExactForm r u c w v B t := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F,fun i j ↦ (hF i j).trans hd,fun x hx y hy ↦
    (h x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd hu.le) (sq_nonneg t))⟩

theorem budget_inv (hc : 1 ≤ B) (h : k*D ≤ B) (hp : 0 ≤ R) :
    k*(D*exp R) ≤ budget B R := by
  rw [← mul_assoc]
  exact mul_le_mul h (exp_le_exp.mpr (le_mul_of_one_le_left hp hc))
    (exp_pos _).le (zero_le_one.trans hc)

end Return

end PMix.Fixed
