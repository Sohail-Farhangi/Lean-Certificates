module

public import PCoeff.ChartMap
public import PCoeff.ChartCoeffs

/-! # A measurable version of the score, with the exact zero convention -/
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


def predicted (w : Block r A J 1) (i : Fin k) (f : Space k)
    (z : Space k × Space k) :=
  Tiles.points r f (spell w) (r.jump (widthMap w z.1) ⬝ᵥ f ≤ 0) i z.1 z.2

theorem offset_meas (w : Block r A J 1) (f : Space k) :
    Measurable (fun z : Space k × Space k ↦ r.jump (widthMap w z.1) ⬝ᵥ f) :=
  (offset_cont r f).measurable.comp ((width_meas w).comp measurable_fst)

theorem predicted_meas (w : Block r A J 1) (i : Fin k) (f : Space k) :
    Measurable (predicted w i f) := by
  let E := {z : Space k × Space k | r.jump (widthMap w z.1) ⬝ᵥ f ≤ 0}
  have he : MeasurableSet E := measurableSet_le (offset_meas w f) measurable_const
  let F := fun (p : Prop) (z : Space k × Space k) ↦ Tiles.points r f (spell w) p i z.1 z.2
  have hm : predicted w i f = E.piecewise (F True) (F False) := by
    ext z
    by_cases h : z ∈ E
    · rw [Set.piecewise,ite_eq_left h]
      change r.jump (widthMap w z.1) ⬝ᵥ f ≤ 0 at h
      simp [predicted,h,F]
    rw [Set.piecewise,ite_eq_right h]
    change ¬ r.jump (widthMap w z.1) ⬝ᵥ f ≤ 0 at h
    simp [predicted,h,F]
  rw [hm]
  exact (points_cont _ _ _ _ _).measurable.piecewise he (points_cont _ _ _ _ _).measurable

end Return
end PMix.Fixed
