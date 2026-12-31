module

public import PCoeff.LevelMotion
public import PCoeff.LevelLower

/-! # If the displacement cutoff breaks, the old level is in the uncertainty band -/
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


def swing (δ : ℝ) (H : Block r A J 1) :=
  (δ^2/2)⁻¹ * PMix.Fixed.Pencil.price r (depth A H) * Speed.length (spell H)

include C hs hb hw

theorem cutoff (hx : x ∈ slice J) (hx' : x' ∈ slice J) (hy : y ∈ source r A)
    (hd : 0 < δ) (hδ : ∀ x ∈ slice J, ∀ i, δ ≤ x i)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (ht : Speed.length A * u ≤ δ^2 / 2)
    (hh : Wins H u x y f) (he : ‖x'-x‖ ≤ e)
    (hl : swing δ H * e < -level H u x y f) :
    ∀ i, |r.jump (widthMap H x') ⬝ᵥ f| ≤ widthMap H x' i := by
  have h₁ := scene_motion C hs hx hy hu.2 hh he
  rw [scene_jump C H hx',scene_jump C H hx] at h₁
  have h₂ := hl.trans_le (level_lower C hs hx hy hu hh.1)
  have hp : 0 < δ^2/2 := by positivity
  have h₃ : PMix.Fixed.Pencil.price r (depth A H) * (Speed.length (spell H) * e) <
      δ^2/2 * Speed.length (spell H) := by
    apply (inv_mul_lt_iff₀ hp).mp
    rw [swing] at h₂
    convert h₂ using 1
    ring
  have hd' : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  have h₄ := (mul_le_mul_of_nonneg_left
    ((drift C hs hb hw hu.1.le (width_apply C H hx).1 hy hh.2).trans ht) hd'.le).trans
    (mul_le_mul_of_nonneg_right (den_le C H hx) hp.le)
  have h₅ := mul_le_mul_of_nonneg_right (den_lower C H (hδ x' hx')) hd.le
  have hd'' : 0 < den H x' := mass_pos (C.loop H).positiveColumns.col hx'.2
  intro i
  refine le_trans ?_ (hδ _ (width_apply C H hx').1 i)
  apply le_of_mul_le_mul_left _ hd''
  linarith only [h₁,h₃,h₄,h₅]

end Return

end PMix.Fixed
