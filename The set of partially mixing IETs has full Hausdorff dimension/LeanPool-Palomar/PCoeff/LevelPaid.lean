module

public import PCoeff.LevelBill

/-! # The four estimates paid for by the common bound -/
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

open PMix.Fixed.Pencil

variable {x' y' : Space k} {e E D : ℝ}


structure Pays (δ D : ℝ) (H : Block r A J 1) (R : ℝ) : Prop where
  size : (sizeBound r (depth A H):ℝ) ≤ R
  mat : matCost H ≤ R
  sway : swing δ H * D ≤ R
  shift : slope H * D + 2 * Speed.length A * Speed.length (spell H) ≤ R

include C

theorem pays (δ : ℝ) (hD : 0 ≤ D) {R : ℝ} (h : bill δ D H ≤ R) :
    Pays δ D H R := by
  have : NeZero k := C.ne
  have hL := Speed.length_pos (spell H)
  have hA := Speed.length_pos A
  have hF := formBound_nn r
  have hs : 0 ≤ (sizeBound r (depth A H):ℝ) := Nat.cast_nonneg _
  have hM : 0 ≤ matCost H := by unfold matCost; positivity
  have hS : 0 ≤ swing δ H * D := by unfold swing; positivity
  have hP : 0 ≤ slope H * D + 2 * Speed.length A * Speed.length (spell H) := by
    unfold slope; positivity
  unfold bill at h
  constructor <;> linarith only [h,hs,hM,hS,hP]

theorem pays_all (hd : 0 < δ) (hD : 0 ≤ D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H : Block r A J 1, ∀ u : ℝ,
      δ < Speed.length (spell H) * (Speed.length A * u) →
        Pays δ D H (u * Pressure.budget K (roof 1 H)) := by
  have : NeZero k := C.ne
  have hA := Speed.length_pos A
  have hm := Grows.mul (Grows.mul (grows_length C)
    (Grows.const _ (div_pos hA hd).le)) (grows_bill C δ hD)
  obtain ⟨K,hK,h⟩ := hm.budget_exists
  refine ⟨K,hK,fun H u hu ↦ pays C δ hD ?_⟩
  have hL := Speed.length_pos (spell H)
  have hr : 0 ≤ roof 1 H := (mul_nonneg (Nat.cast_nonneg 1) C.log_pos.le).trans (C.linear H)
  have hp : 0 < u := pos_of_mul_pos_right
    (pos_of_mul_pos_right (hd.trans hu) hL.le) hA.le
  have h₁ := (show Grows (roof 1) _ from grows_bill C δ hD)
  obtain ⟨_,_,_,_,h₁⟩ := h₁
  have hi : 1 ≤ u * (Speed.length (spell H) * (Speed.length A / δ)) := by
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hd]
    linarith only [hu]
  refine (le_mul_of_one_le_left (h₁ H hr).1 hi).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h H hr) hp.le

end Return

end PMix.Fixed
