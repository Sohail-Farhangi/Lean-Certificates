module

public import PCoeff.Detector

/-! # Reading the two exterior tiles in a centered word -/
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

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

variable {u b D : ℝ}


open Pressure.Gauge
variable (H : Detector r A J) {c : Block r A J 1} {w v : Block r A J n}

theorem read_tiles
    (h : Reads id ξ s (Fin.append (Fin.append w c) v)) :
    ξ (s+n) = c 0 ∧ future C ξ (s+n+1) ∈ tile v ∧ pastAt C hs ξ (s+n) ∈ reverseTile w := by
  obtain ⟨h₁,h₂⟩ := h.split
  obtain ⟨h₃,h₄⟩ := h₁.split
  have hv : part ξ (s+n+1) n = v := by
    rw [show s+n+1=s+↑(n+1:ℕ) by omega]
    exact funext h₂
  have hw : rearWord ξ (s+n) n = w := by
    rw [rearWord,add_sub_cancel_right]
    exact funext h₃
  refine ⟨by simpa using h₄ 0,?_,?_⟩
  · rw [← hv]; exact future_tile C ξ _ _
  rw [← hw]; exact past_tile C hs ξ _ _

end Return

end PMix.Fixed
