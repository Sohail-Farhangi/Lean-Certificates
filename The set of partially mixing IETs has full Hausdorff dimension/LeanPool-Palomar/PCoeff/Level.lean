module

public import PCoeff.GrowthDepth

/-! # At the actual widths, a hit is on the nonpositive side of the pencil -/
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


def scene (H : Block r A J 1) (x : Space k) := product ℝ (spell H) *ᵥ x

def level (H : Block r A J 1) (u : ℝ) (x y f : Space k) :=
  residual r f u (scene H x) y

include C

theorem scene_pos (H : Block r A J 1) (hx : x ∈ slice J) (i : Fin k) :
    0 < scene H x i := by
  have hw : Widths (spell H) (scene H x) x :=
    (C.loop H).width_iff.mpr ⟨(slice_normal C hx).1,rfl⟩
  exact hw.positive i

theorem scene_le (H : Block r A J 1) (hx : x ∈ slice J) (i : Fin k) :
    scene H x i ≤ Speed.length (spell H) := by
  have he : ∑ j, scene H x j = den H x := rfl
  exact (single_le_sum (fun j _ ↦ (scene_pos C H hx j).le) (mem_univ i)).trans
    (he.le.trans (den_le C H hx))

include hs in
theorem level_eq (hx : x ∈ slice J) (hf : Short H f) (u : ℝ) (y : Space k) :
    level H u x y f = den H x * residual r f u (widthMap H x) y := by
  rw [level,scene,width_map C H hx.2]
  exact residual_scale hs (slice_normal C (width_apply C H hx).1).1
    (mass_pos (C.loop H).positiveColumns.col hx.2) (short_words C hs hf) _ _

end Return

end PMix.Fixed
