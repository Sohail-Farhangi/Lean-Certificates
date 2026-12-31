module

public import PCoeff.EdgeGuard

/-! # Passing strict local levels to the finite guard -/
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


include C

theorem toll_zero : Tendsto (toll A) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt C.large)

include hs in
theorem guarded (w : Block r A J n) (c : Block r A J m) {j : ℕ} (v : Block r A J j)
    (hu : u < 1) (hB : 1-u + toll A n < B)
    (hh : ∀ x ∈ tile v, ∀ y ∈ reverseTile w, Above r (widthMap c x) y f B) :
    guard u (Fin.append (Fin.append w c) v) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_sub_iff_add_lt.mpr hB)
  exact guard_split C hs w c v ((sub_pos.mpr hu).trans hb) hb (lt_sub_iff_add_lt.mp hb').le hh

end Return

end PMix.Fixed
