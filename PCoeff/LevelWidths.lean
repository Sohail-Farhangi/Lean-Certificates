module

public import PCoeff.Level

/-! # Width perturbation at physical scale -/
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

include C

theorem scene_shift (H : Block r A J 1) (x' x : Space k) :
    ‖scene H x' - scene H x‖ ≤ Speed.length (spell H) * ‖x' - x‖ := by
  rw [scene,scene,← Matrix.mulVec_sub]
  exact product_norm (C.loop H) _

theorem den_lower (H : Block r A J 1) (h : ∀ i, δ ≤ x i) :
    δ * Speed.length (spell H) ≤ den H x := by
  change _ ≤ ∑ i, (product ℝ (spell H) *ᵥ x) i
  rw [Speed.length_eq,sum_comm,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mulVec,dotProduct,mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (h j) ((C.loop H).positiveColumns.nonneg _ _)

end Return

end PMix.Fixed
