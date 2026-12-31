module

public import PCoeff.SpanAlarm
public import PCoeff.HazardTune
public import PCoeff.PlumeChart

/-! # Uniform tuning for every coordinate plan -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed




namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}

namespace Span
open Suspend Real
variable {φ : (Fin k → ℝ) →ₗ[ℝ] ℝ}

open Hinge.Strand Hinge.Strand.Plume
variable {P : Plan k} {t Q K : ℝ}


def adjust (P : Plan k) (a t : ℝ) (m : Fin k) := 2 / P.horizontal a t m

theorem adjust_bounds (P : Plan k) (hu : 0 < u) (ha : u ≤ a) (hh : a ≤ 1)
    (ht : a*t ∈ Icc u 2) :
    Tall (adjust P a t) ∧ ∀ m, adjust P a t m ≤ 2/u := by
  have h (m : Fin k) : P.horizontal a t m ∈ Icc u 2 := by
    unfold Plan.horizontal
    split_ifs
    · exact ⟨ht.1.trans ht.2,le_rfl⟩
    · exact ht
    exact ⟨ha,hh.trans (by norm_num)⟩
  exact ⟨fun m ↦ (one_le_div (hu.trans_le (h m).1)).mpr (h m).2,
    fun m ↦ div_le_div_of_nonneg_left (by norm_num) hu (h m).1⟩

theorem cancel_adjust (P : Plan k) (ha : 0 < a) (ht : 0 < a*t) (x : Fin k → ℝ) :
    P.expand a t (Matrix.toLin' (diagonal (adjust P a t)) x) = (2:ℝ) • x := by
  funext m
  have hp : 0 < P.horizontal a t m := by
    unfold Plan.horizontal
    split_ifs <;> first | assumption | norm_num
  rw [P.expand_at,Matrix.toLin'_apply,Matrix.mulVec_diagonal,← mul_assoc,adjust,
    mul_div_cancel₀ _ hp.ne',Pi.smul_apply,smul_eq_mul]

end Span
end Hazard
end Prism
end PMix.Fixed
