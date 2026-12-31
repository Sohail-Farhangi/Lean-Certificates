module

public import PCoeff.LevelWidths

/-! # Moving the signed displacement at the physical scale -/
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


theorem jump_scale (r : Rows (Fin k)) (d : ℝ) (x f : Space k) :
    r.jump (d • x) ⬝ᵥ f = d * (r.jump x ⬝ᵥ f) := by
  have he : r.jump (d • x) = d • r.jump x := by
    funext i; simp only [Rows.jump,position_smul,Pi.smul_apply,smul_eq_mul,mul_sub]
  rw [he,smul_dotProduct]; rfl

include C

theorem scene_jump (H : Block r A J 1) (hx : x ∈ slice J) (f : Space k) :
    |r.jump (scene H x) ⬝ᵥ f| = den H x * |r.jump (widthMap H x) ⬝ᵥ f| := by
  have hd : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  rw [scene,width_map C H hx.2,jump_scale,abs_mul,abs_of_pos hd]

include hs in
theorem scene_motion (hx : x ∈ slice J) (hy : y ∈ source r A)
    (hu : u < 1) (hh : Wins H u x y f) (he : ‖x'-x‖ ≤ e) :
    |r.jump (scene H x') ⬝ᵥ f| - |r.jump (scene H x) ⬝ᵥ f| ≤
      PMix.Fixed.Pencil.price r (depth A H) * (Speed.length (spell H) * e) := by
  have : NeZero k := C.ne
  obtain ⟨_,_,_,w,hw,_,hv⟩ := good_nonempty
    (positive_score C hs hu (width_apply C H hx).1 hy hh.2)
  have h : w ∈ eligible r f := ⟨hw,hv⟩
  have hl := short_words C hs hh.1 w h
  have hp : PMix.Fixed.Pencil.price r w.length ≤ PMix.Fixed.Pencil.price r (depth A H) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hl 1)
  have ht := ((offset_bound r w).mono hp).lip (scene H x') (scene H x)
  rw [off_eq hs.1 h,off_eq hs.1 h]
  exact (abs_sub_abs_le_abs_sub _ _).trans (ht.trans (mul_le_mul_of_nonneg_left
    ((scene_shift C H x' x).trans (mul_le_mul_of_nonneg_left he (Speed.length_pos _).le))
    (Nat.cast_nonneg _)))

end Return

end PMix.Fixed
