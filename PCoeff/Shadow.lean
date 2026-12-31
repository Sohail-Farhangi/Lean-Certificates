module

public import PCoeff.ReturnStrip
public import PCoeff.SideSplit

/-! # Separating the two slab tests for a bilinear form -/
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

def shadow (H : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) (t : ℝ)
    (v : Block r A J n) := ∀ x ∈ tile v, |(H *ᵥ x) i| ≤ t * |H i j|

def paired (H : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) (t : ℝ)
    (w : Block r A J m) (v : Block r A J n) :=
  ∀ x ∈ tile v, ∀ y ∈ reverseTile w, |y ⬝ᵥ (H *ᵥ x)| ≤ t^2 * |H i j|

theorem shadow_mass (hh : H i j ≠ 0) (ht : 0 < t) (n : ℕ) :
    (gauge C M).mass {v : Block r A J n | shadow H i j t v} k ≤ C.frontPrice * t := by
  refine front_strip C M _ (y:=H i) hh ht ?_
  intro w hw x hx
  refine ⟨bound_simplex hx.2,?_⟩
  rw [dotProduct_comm]
  exact hw x hx

include C M hs hc in
theorem unshadow_mass (ht : 0 < t) (v : Block r A J n) (hv : ¬ shadow H i j t v)
    (E : Set (Block r A J m)) (he : ∀ w ∈ E, paired H i j t w v) :
    (gauge C M).mass E k ≤ rearPrice r A * t := by
  unfold shadow at hv
  push Not at hv
  obtain ⟨x,hx,h'⟩ := hv
  have hh := (mul_nonneg ht.le (abs_nonneg _)).trans_lt h'
  refine rear_strip C M hs hc E (abs_pos.mp hh) ht ?_
  intro w hw y hy
  refine ⟨norm_of_base hs (reverse_inside C hs w hy),(he w hw x hx y hy).trans ?_⟩
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h'.le ht.le

end Return

end PMix.Fixed
