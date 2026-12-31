module

public import PCoeff.LevelPaid

/-! # The central matrix nearby gives a witness for the boundary test -/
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


include C hs

theorem near_level (hx : x ∈ tile V) (hy : y ∈ reverseTile w)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (hh : Wins H u x y f) (hR : 0 ≤ R)
    (hp : Pays δ D H (u*R)) (hl : -level H u x y f ≤ u*R*e) :
    Sample r u H w V R e := by
  have hx' := C.contained V hx
  obtain ⟨F,hF,hG,he⟩ := level_certificate C hs hx' hh.1 hu y
  refine ⟨F,fun i j ↦ (hF i j).trans (hp.size.trans (mul_le_of_le_one_left hR hu.2.le)),
    fun i j ↦ (hG i j).trans hp.mat,x,hx,y,hy,?_⟩
  rw [← he,abs_of_nonpos (level_nonpos C hs hx' hh)]
  exact hl

end Return

end PMix.Fixed
