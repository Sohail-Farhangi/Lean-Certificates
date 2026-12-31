module

public import PCoeff.LevelGain
public import PCoeff.EdgeCompl

/-! # A signed level cannot be below minus the physical area -/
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


theorem nonnegative_loss (hx : ∀ i, 0 < x i) (hy : y ∈ cone r)
    (f : Space k) : 0 ≤ PMix.Fixed.Pencil.loss r f x y := by
  rw [PMix.Fixed.Pencil.loss,sub_nonneg,Edge.value]
  exact (le_add_of_nonneg_right (show 0 ≤ Edge.weight r x y (good r x f (r.jump x ⬝ᵥ f))ᶜ from
    add_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (hy.1 i) measureReal_nonneg)
      (sum_nonneg fun i _ ↦ mul_nonneg (hy.2 i) measureReal_nonneg))).trans_eq
    (weight_compl (meas_good _ _ _ _) _ hx _)

include C hs

theorem level_lower (hx : x ∈ slice J) (hy : y ∈ source r A)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (hf : Short H f) :
    -level H u x y f ≤ Speed.length (spell H) := by
  rw [level_eq C hs hx hf,← mul_neg]
  refine (mul_le_of_le_one_right (mass_pos (C.loop H).positiveColumns.col hx.2).le ?_).trans
    (den_le C H hx)
  have hh := (width_apply C H hx).1
  have h₁ := (area_normal C hs hh hy).2
  have h₂ := nonnegative_loss (slice_normal C hh).1 (source_base C hs hy).1 f
  rw [PMix.Fixed.Pencil.residual]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hu.1.le,hu.2]

end Return

end PMix.Fixed
