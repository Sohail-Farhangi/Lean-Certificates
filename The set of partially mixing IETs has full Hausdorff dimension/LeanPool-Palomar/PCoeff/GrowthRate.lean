module

public import PCoeff.GrowthDepth

/-! # Explicit control of the number and slopes of active pieces -/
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


include C

theorem grows_price :
    Moderate (fun H : Block r A J 1 ↦ (PMix.Fixed.Pencil.price r (depth A H) : ℝ)) := by
  simp only [PMix.Fixed.Pencil.price,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact Grows.mul (Grows.const _ (Nat.cast_nonneg _))
    (Grows.add (grows_depth C) (Grows.const _ zero_le_one))

theorem grows_rate :
    Moderate (fun H : Block r A J 1 ↦ (PMix.Fixed.Pencil.rate r (depth A H) : ℝ)) := by
  have h := Grows.add (grows_price C) (grows_price C)
  simp only [PMix.Fixed.Pencil.rate,capacity,PMix.Fixed.Pencil.limit,Nat.cast_mul,Nat.cast_add,
    Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  exact Grows.mul (Grows.pow (Grows.add (Grows.mul
    (Grows.const _ (by norm_num : (0:ℝ) ≤ 2)) h) (Grows.const _ zero_le_one)) k) (Grows.add h h)

theorem grows_size :
    Moderate (fun H : Block r A J 1 ↦ (sizeBound r (depth A H) : ℝ)) := by
  have h := Grows.mul (Grows.const _ (Nat.cast_nonneg (fee r) : (0:ℝ) ≤ _))
    (Grows.add (Grows.const _ zero_le_one) (grows_rate C))
  simp only [sizeBound,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact Grows.mul (Grows.const _ (Nat.cast_nonneg k)) (Grows.add h h)

end Return

end PMix.Fixed
