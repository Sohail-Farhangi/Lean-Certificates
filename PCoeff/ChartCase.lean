module

public import PCoeff.ChartPredict

/-! # A measurable branch criterion in exit coordinates -/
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
open Traverse
variable {x' y' : Space k} {ε ρ : ℝ} {o : Fin k}


open PMix.Fixed.Mosaic

open scoped Classical


def accepted (w : Block r A J 1) (i : Fin k) (u : ℝ) (f : Space k) :=
  {z : Space k × Space k | Short w f ∧
    (∀ j, |r.jump (widthMap w z.1) ⬝ᵥ f| ≤ widthMap w z.1 j) ∧
    den w z.1 * ((1-u) * (height r z.2 ⬝ᵥ widthMap w z.1)) ≤ predicted w i f z}

theorem accepted_meas (w : Block r A J 1) (i : Fin k) (u : ℝ) (f : Space k) :
    MeasurableSet (accepted w i u f) := by
  have h₁ : MeasurableSet {z : Space k × Space k | Short w f} := MeasurableSet.const _
  have h₂ : MeasurableSet {z : Space k × Space k |
      ∀ j, |r.jump (widthMap w z.1) ⬝ᵥ f| ≤ widthMap w z.1 j} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (continuous_abs.measurable.comp (offset_meas w f))
      ((measurable_pi_apply j).comp ((width_meas w).comp measurable_fst))
  exact h₁.inter (h₂.inter (measurableSet_le (((den_cont w).measurable.comp measurable_fst).mul
    (measurable_const.mul (block_area w))) (predicted_meas w i f)))

include C hs in
theorem accepted_iff (hr : Rail r i) (hx : x ∈ slice J) (hd : Distinct r i x ε)
    (he : 0 < ε) :
    (x,y) ∈ accepted H i u f ↔ Wins H u x y f := by
  have hn : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  unfold accepted Wins Above
  simp only [mem_ofPred_eq]
  apply and_congr_right
  intro hf
  rw [predicted,← exact_score C hs hr hx hd he hf y,mul_le_mul_iff_right₀ hn]

end Return
end PMix.Fixed
