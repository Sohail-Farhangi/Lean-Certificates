module

public import PCoeff.PressureFloor
public import PCoeff.PressureBound
public import PCoeff.Data

/-! # The remaining analytic tests for a marked section -/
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


variable {X : Type} (W : ℝ → Window (Gaps r A J) X)

structure Boundary (C : Cut r A J) (M : Margin r A J a)
    (W : ℝ → Window (Gaps r A J) X) : Prop where
  small : ∀ n w, ∀ᶠ u in 𝓝[>] (0:ℝ), w ∈ (W u).safe n
  band : ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝[>] (0:ℝ),
    ∀ j, (gauge C M).toll (W u).bad a j ≤ ε * ρ^j

theorem Boundary.ready (H : Boundary C M W) :
    Nonempty (Data (gauge C M) W) := by
  obtain ⟨δ,_,h,_⟩ := C.constants
  obtain ⟨ρ,hρ,hb⟩ := H.band
  have hp := h.positive
  exact ⟨⟨(1/2)/(1+δ⁻¹^k),by positivity,pressureFloor C M h,
    1,pressureCeiling C M,H.small,ρ,hρ,hb⟩⟩

def sectionOf (H : Boundary C M W) : Section k where
  alphabet := Gaps r A J
  states := X
  gauge := gauge C M
  tests := W
  top := rfl
  data := Classical.choice (H.ready C M W)

end Return

end PMix.Fixed
