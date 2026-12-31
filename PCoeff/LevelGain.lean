module

public import PCoeff.Level

/-! # Turning a negative residual into a positive margin above the target -/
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


include C hs

theorem level_nonpos (hx : x ∈ slice J) (hh : Wins H u x y f) :
    level H u x y f ≤ 0 := by
  rw [level_eq C hs hx hh.1]
  refine mul_nonpos_of_nonneg_of_nonpos (mass_pos (C.loop H).positiveColumns.col hx.2).le ?_
  rw [PMix.Fixed.Pencil.residual,PMix.Fixed.Pencil.loss]
  linarith only [hh.2.2]

theorem raise_level (hx : x ∈ slice J) (hy : y ∈ source r A) (hf : Short H f)
    (hδ : 0 ≤ δ)
    (hh : level H u x y f ≤ -(δ * Speed.length (spell H)))
    (hj : ∀ i, |r.jump (widthMap H x) ⬝ᵥ f| ≤ widthMap H x i) :
    Above r (widthMap H x) y f (1-u+δ) := by
  refine ⟨hj,?_⟩
  have ha := (area_normal C hs (width_apply C H hx).1 hy).2
  rw [level_eq C hs hx hf] at hh
  have hd : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  have he : residual r f u (widthMap H x) y ≤ -δ := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hh,mul_le_mul_of_nonneg_left (den_le C H hx) hδ]
  rw [PMix.Fixed.Pencil.residual,PMix.Fixed.Pencil.loss] at he
  linarith only [he,mul_le_mul_of_nonneg_left ha hδ]

end Return

end PMix.Fixed
