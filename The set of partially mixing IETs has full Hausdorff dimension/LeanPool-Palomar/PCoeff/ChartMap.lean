module

public import PCoeff.ChartWords
public import PCoeff.ShellReturn

/-! # Measurability of normalized projective coordinates on a block -/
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


theorem width_meas (w : Block r A J n) : Measurable (widthMap w) :=
  Sector.proj_meas (L:=breadth k) (T:=Matrix.toLin' (product ℝ (spell w)))

theorem den_cont (w : Block r A J n) : Continuous (den w) :=
  (breadth k).continuous_of_finiteDimensional.comp
    (Matrix.toLin' (product ℝ (spell w))).continuous_of_finiteDimensional

theorem block_area (w : Block r A J n) :
    Measurable (fun z : Space k × Space k ↦ height r z.2 ⬝ᵥ widthMap w z.1) :=
  (Sector.pairing_cont (H:=row r)).measurable.comp
    (((width_meas w).comp measurable_fst).prodMk measurable_snd)

theorem block_inj (C : Cut r A J) (w : Block r A J n) :
    InjOn (fun z : Space k × Space k ↦ (widthMap w z.1,z.2)) (slice J ×ˢ inlet r A) := by
  intro a ha b hb he
  have hh := congrArg Prod.snd he
  exact Prod.ext (Sector.proj_inj (breadth_patch C) (breadth_branch C w) ha.1 hb.1
    (congrArg Prod.fst he)) hh

end Return
end PMix.Fixed
