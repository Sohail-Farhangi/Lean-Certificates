module

public import PCoeff.RecoverPair
public import PCoeff.Principal

/-! # Evaluating hits in the finite-dimensional section -/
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

open Sector
variable {U V : Set (Space k)}

open Rare
variable {b : ℝ} {w : Block r A J n}

variable (H : Detector r A J) {u ρ κ : ℝ}


def observed (u : ℝ) :=
  {e : Endpoints k | e.2 ∈ inlet r A ∧ ∃ w : Block r A J 1, ∃ z ∈ slice J,
    widthMap w z = e.1 ∧ H u (w 0) z e.2}

include C in
theorem single_unique {w v : Block r A J 1} (hx : x ∈ slice J) (hz : z ∈ slice J)
    (h : widthMap w x = widthMap v z) : w = v ∧ x = z := by
  have he : w = v := by
    by_contra hn
    have hh := (width_apply C w hx).2
    rw [h] at hh
    exact Set.disjoint_left.mp (C.disjoint 1 hn) hh (width_apply C v hz).2
  subst v
  exact ⟨rfl,proj_inj (breadth_patch C) (breadth_branch C w) hx hz h⟩

include M hc in
theorem first_geometric (u : ℝ) :
    firstMass C hs H u = (pairedLaw r A J).real (observed H u) := by
  apply measureReal_congr
  filter_upwards [decode_future C M,decode_past C hs hc,law_support C hs] with e hx hy hg
  let ξ := decode r A J e
  have he : widthMap (part ξ 0 1) (future C ξ 1) = e.1 := by
    simpa only [Nat.cast_one,zero_add] using (future_word C ξ 0 1).trans hx.symm
  have hf : part ξ 0 1 0 = ξ 0 := by simp [part]
  apply propext
  change H u (ξ 0) (future C ξ 1) (pastAt C hs ξ 0) ↔ _
  rw [← hy,← hf]
  refine ⟨fun h ↦ ⟨hg.2,_,_,future_base C ξ 1,he,h⟩,?_⟩
  rintro ⟨_,w,z,hz,hw,h⟩
  obtain ⟨rfl,rfl⟩ := single_unique C hz (future_base C ξ 1) (hw.trans he.symm)
  exact h

end Return

end PMix.Fixed
