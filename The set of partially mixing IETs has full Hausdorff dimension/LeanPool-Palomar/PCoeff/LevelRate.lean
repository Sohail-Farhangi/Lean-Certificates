module

public import PCoeff.SplitPrice
public import PCoeff.EdgeStrict

/-! # One common decay rate for the endpoint tiles and alignment loss -/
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

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}

variable (hb : Bent r) (hw : Swept r A)


variable {x' y' : Space k} {e E D : ℝ}

variable {V : Block r A J n} {R : ℝ}


include C M hs hc in
theorem layer_rate :
    ∃ D b : ℝ, 0 ≤ D ∧ 0 < b ∧ ∀ n : ℕ,
      toll A n ≤ Speed.length A * exp (-b*n) ∧
      (∀ V : Block r A J n, ∀ x ∈ tile V, ∀ x' ∈ tile V, ‖x'-x‖ ≤ D * exp (-b*n)) ∧
      (∀ w : Block r A J n, ∀ y ∈ reverseTile w, ∀ y' ∈ reverseTile w, ‖y'-y‖ ≤ D * exp (-b*n)) := by
  let P := forwardPlane C M
  let Q := reversePlane C M hs hc
  let b := min (log (k:ℝ)) (min P.a Q.a)
  have h₁ : b ≤ P.a := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : b ≤ Q.a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨P.D + Q.D,b,add_nonneg P.bound Q.bound,
    lt_min C.log_pos (lt_min P.positive Q.positive),fun j ↦ ⟨?_,?_,?_⟩⟩
  · rw [toll,div_eq_mul_inv,← Real.exp_log (zero_lt_one.trans C.large),← Real.exp_nat_mul,
      ← Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) ((Nat.cast_nonneg _).trans (Speed.length_ge _))
    linarith only [mul_le_mul_of_nonneg_right (show b ≤ log (k:ℝ) from min_le_left _ _)
      (Nat.cast_nonneg (α:=ℝ) j)]
  · intro v x hx z hz
    exact (P.diameter v z hz x hx).trans (mul_le_mul (le_add_of_nonneg_right Q.bound)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h₁) (Nat.cast_nonneg _)))
      (exp_pos _).le (add_nonneg P.bound Q.bound))
  intro w y hy z hz
  exact (Q.diameter w z hz y hy).trans (mul_le_mul (le_add_of_nonneg_left P.bound)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h₂) (Nat.cast_nonneg _)))
    (exp_pos _).le (add_nonneg P.bound Q.bound))

end Return

end PMix.Fixed
