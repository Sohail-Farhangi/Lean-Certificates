module

public import PCoeff.Shadow
public import PCoeff.CostCover

/-! # A single bilinear test on a product of return tiles -/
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


def Cut.charge := C.frontPrice + rearPrice r A

include C hs in
theorem charge_pos : 0 < C.charge := by
  have : NeZero k := C.ne
  have hh := constant_pos (A:=A) hs
  have hb := coneVolume_real_pos C.base_pos
  unfold Cut.charge Cut.frontPrice rearPrice
  positivity

include C M hs hc in
theorem charge_pair (hh : H i j ≠ 0) (ht : 0 < t)
    (E : Set (Block r A J (m+1+n))) (c : Block r A J 1)
    (he : ∀ u : Block r A J m, ∀ v : Block r A J n, u ∈ fibre E c v → paired H i j t u v) :
    (gauge C M).cost (m:=m) (l:=n) E c k ≤ C.charge*t := by
  have : NeZero k := C.ne
  have hb : 0 ≤ rearPrice r A * t :=
    mul_nonneg (div_nonneg (by positivity) (constant_pos hs).le) ht.le
  rw [Cut.charge,add_mul]
  refine ((gauge C M).cost_split (pressureCeiling C M) E c
    {v : Block r A J n | shadow H i j t v} hb ?_).trans
      (add_le_add (shadow_mass C M hh ht n) le_rfl)
  intro v hv
  exact unshadow_mass C M hs hc ht v hv _ fun u hu ↦ he u v hu

end Return

end PMix.Fixed
