module

public import PCoeff.ClockTall
public import PCoeff.TravelRead

/-! # Recovering physical widths on every original induction path -/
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


variable {ξ : ℕ → Gaps r A J} {X : ℕ → Space k}
include C

theorem slice_normal (hx : x ∈ slice J) : Normalized x := by
  have : NeZero k := C.ne
  obtain ⟨δ,hδ,h⟩ := C.right.slice_floor C.rp
  exact ⟨fun i ↦ hδ.trans_le (h x hx i),hx.2.2⟩

theorem Travel.physical (h : Travel r A J ξ X) (hl : Walk p l r)
    (he : y = project (product ℝ l) (X 0)) (j : ℕ) :
    ∃ s : ℝ, 0 < s ∧ Widths (l++spell (tail ξ 0 j)) y (s • X j) := by
  have : NeZero k := C.ne
  have ht := C.loop (tail ξ 0 j)
  refine ((hl.append ht).branch_iff.mpr ⟨slice_normal C (h.1 j),?_⟩).2.2
  have hr := h.read C 0 j
  rw [zero_add] at hr
  rw [product_append,← ht.positiveColumns.compose (h.1 j).2,hr,he]

end Return

end PMix.Fixed
