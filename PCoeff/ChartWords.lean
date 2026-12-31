module

public import PCoeff.MosaicValue
public import PCoeff.TilesSection

/-! # A witness for a stationary comparison can be taken from a countable set -/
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
open Traverse
variable {x' y' : Space k} {ε ρ : ℝ} {o : Fin k}


open PMix.Fixed.Mosaic

open scoped Classical


include C hs in
theorem word_test (hu : u < 1) (hx : x ∈ slice J) (hy : y ∈ source r A) :
    test r A J u (H 0) x y ↔ ∃ U : List (Fin k), Wins H u x y (vector U) := by
  rw [mem_test]
  constructor
  · rintro ⟨f,hf⟩
    have hw := width_apply C H hx
    have hv := positive_score C hs hu hw.1 hy hf.2
    obtain ⟨_,ht⟩ := good_nonempty hv
    obtain ⟨U,_,_,he⟩ := ht.2.2
    refine ⟨U,?_,?_⟩
    · intro z hz i
      rw [roof_eq hs.1 he]
      exact hf.1 z hz i
    rw [Above,jump_eq hs.1 he,← Mosaic.value_eq he]
    exact hf.2
  rintro ⟨U,hU⟩
  exact ⟨_,hU⟩

end Return
end PMix.Fixed
