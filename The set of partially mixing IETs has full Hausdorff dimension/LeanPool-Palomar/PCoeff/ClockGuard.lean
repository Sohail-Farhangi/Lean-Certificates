module

public import PCoeff.RollStart
public import PCoeff.ClockTransfer
public import PCoeff.ChartSlices

/-! # A strict finite same-class agreement test for a return word -/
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


def guard (u : ℝ) (w : Block r A J n) : Prop :=
  ∃ b : ℝ, 1-u < b ∧ 0 < b ∧ ∃ D : Finset (List (Fin k)),
    ∀ x ∈ tile w, ∀ z ∈ source r A, ∀ s : ℝ, 0 < s →
      Aligned r (s • x) (height r z) D b

theorem upper_margin {b e : ℝ} (h : e < b) (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (d : ℝ) : ∀ᶠ j : ℕ in atTop, (1+ρ^j*d)*e < b := by
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).mul_const d).const_add
    1).mul_const e
  simp only [zero_mul,add_zero,one_mul] at ht
  exact ht.eventually (gt_mem_nhds h)

end Return

end PMix.Fixed
