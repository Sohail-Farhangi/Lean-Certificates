module

public import PCoeff.LevelStable
public import PCoeff.LevelNear

/-! # A single central return either persists or admits a pencil witness -/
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

variable {V : Block r A J n} {R : ℝ}


include C hs hb hw

theorem split_level (hx : x ∈ tile V) (hy : y ∈ reverseTile w)
    (hd : 0 < δ) (hδ : ∀ x ∈ slice J, ∀ i, δ ≤ x i)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (ht : Speed.length A * u ≤ δ^2 / 2)
    (hh : Wins H u x y f) (hx' : ∀ x' ∈ tile V, ‖x'-x‖ ≤ D*e)
    (hy' : ∀ y' ∈ reverseTile w, ‖y'-y‖ ≤ D*e)
    (hp : Pays δ D H (u*R)) (hR : 0 ≤ R) (he₀ : 0 < e)
    (het : toll A n ≤ Speed.length A * e) :
    Stable (test r A J) u w H V ∨ Sample r u H w V R e := by
  have : NeZero k := C.ne
  have hA := Speed.length_pos A
  rcases le_or_gt (-level H u x y f) (u*R*e) with hl|hl
  · exact Or.inr (near_level C hs hx hy hu hh hR hp hl)
  have hg := fun z hz y' hyz ↦ persists C hs hb hw (C.contained _ hx) (C.contained V hz)
    (tile_source C hs _ hy) (tile_source C hs w hyz) hd hδ hu ht hh
    (hx' z hz) (hy' y' hyz) hp he₀ hl
  refine Or.inl ⟨guarded C hs w H V hu.2 ?_ hg,fun z hz y' hyz ↦ mem_test.mpr ?_⟩
  · linarith only [het,mul_pos hA he₀]
  obtain ⟨h₁,h₂⟩ := hg z hz y' hyz
  refine ⟨f,hh.1,h₁,le_trans ?_ h₂⟩
  have ha := (fee_pos C).trans_le (area_normal C hs
    (width_apply C H (C.contained V hz)).1 (tile_source C hs w hyz)).1
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha.le

end Return

end PMix.Fixed
