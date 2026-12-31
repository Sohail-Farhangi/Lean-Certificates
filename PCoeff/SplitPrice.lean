module

public import PCoeff.SplitTest
public import PCoeff.FlagLower

/-! # The relative deficit controls the horizontal displacement -/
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
include C hs

theorem positive_score (hu : u < 1) (hx : x ∈ slice J) (hy : y ∈ source r A)
    (h : Above r x y f (1-u)) : 0 < Edge.value r x y f (r.jump x ⬝ᵥ f) :=
  (mul_pos (sub_pos.mpr hu) ((fee_pos C).trans_le (area_normal C hs hx hy).1)).trans_le h.2

include hb hw in
theorem drift (hu : 0 ≤ u) (hx : x ∈ slice J) (hy : y ∈ source r A)
    (h : Above r x y f (1-u)) : |r.jump x ⬝ᵥ f| ≤ Speed.length A * u := by
  obtain ⟨i,j,ht,hd,hb⟩ := hb
  have ht' : (Speed.length A)⁻¹ ≤ Suspend.up r y j :=
    swept_floor C hs hw hy (s:=.bottom) ht
  have hd' : (Speed.length A)⁻¹ ≤ dn r y j := swept_floor C hs hw hy (s:=.top) hd
  have h₁ := (slice_normal C hx).1
  have h₂ := linear_loss hs.1 h₁ (hb x h₁) h.1 (source_base C hs hy).1
    (fee_pos C).le ht' hd' f
  rw [← inv_mul_le_iff₀ (inv_pos.mp (fee_pos C))]
  linarith only [h₂,h.2,mul_le_mul_of_nonneg_left (area_normal C hs hx hy).2 hu]

end Return

end PMix.Fixed
