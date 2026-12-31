module

public import PCoeff.LevelCutoff
public import PCoeff.LevelChange
public import PCoeff.LevelMatrix
public import PCoeff.GrowthRate

/-! # Combining all central costs in one polynomial -/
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


def bill (δ D : ℝ) (H : Block r A J 1) :=
  (sizeBound r (depth A H):ℝ) + matCost H + swing δ H * D +
    (slope H * D + 2 * Speed.length A * Speed.length (spell H))

include C

theorem grows_slope :
    Moderate (fun H : Block r A J 1 ↦ slope H) := by
  simp only [slope,Nat.cast_add,Nat.cast_one]
  exact Grows.mul (Grows.mul (Grows.const _ (by positivity))
    (Grows.add (Grows.add (Grows.add (Grows.const _ zero_le_one) (grows_rate C))
      (Grows.const _ zero_le_one)) (Grows.const _ (Nat.cast_nonneg _)))) (grows_length C)

theorem grows_swing (δ : ℝ) :
    Moderate (fun H : Block r A J 1 ↦ swing δ H) :=
  Grows.mul (Grows.mul (Grows.const _ (by positivity)) (grows_price C)) (grows_length C)

theorem grows_mat :
    Moderate (fun H : Block r A J 1 ↦ matCost H) :=
  Grows.mul (Grows.add (grows_size C) (Grows.const _ (formBound_nn r))) (grows_length C)

theorem grows_bill (δ : ℝ) (hD : 0 ≤ D) :
    Moderate (fun H : Block r A J 1 ↦ bill δ D H) := by
  have hA := (Nat.cast_nonneg _).trans (Speed.length_ge A)
  exact Grows.add (Grows.add (Grows.add (grows_size C) (grows_mat C))
    (Grows.mul (grows_swing C δ) (Grows.const _ hD)))
    (Grows.add (Grows.mul (grows_slope C) (Grows.const _ hD))
      (Grows.mul (Grows.const _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hA)) (grows_length C)))

end Return

end PMix.Fixed
