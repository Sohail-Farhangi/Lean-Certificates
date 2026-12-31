module

public import PCoeff.Suffix
public import PCoeff.MarkerSuffix
public import PCoeff.ReturnBranch

/-! # Disjoint incoming branches at a marked cut -/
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

open Suspend PMix.Marker
variable (hs : r.Valid) (hc : Clean (A++J))


def prior (i : Gaps r A J) := past r (A ++ Rauzy.segment A J i.val)

include C in
theorem prior_skip (w : List (Gaps r A J)) :
    ∃ t, Walk r t r ∧ A ++ Rauzy.expand w = t ++ A := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],.nil _,by simp [Rauzy.expand]⟩
  | append_singleton w i _ =>
    refine ⟨A ++ Rauzy.expand w ++ J ++ i.val,
      ((C.left.append (expand_walk C.left C.right w)).append C.right).append i.property.1,?_⟩
    simp [Rauzy.expand,Rauzy.segment]

include C hs hc in
theorem prior_unique {i j : Gaps r A J} (hi : x ∈ prior i) (hj : x ∈ prior j) : i = j := by
  have : NeZero k := C.ne
  have hl := fun u : Gaps r A J ↦ C.left.append (segment_walk C.left C.right u.property.1)
  rcases le_total (A ++ Rauzy.segment A J i.val).length
    (A ++ Rauzy.segment A J j.val).length with h|h
  · obtain ⟨t,ht,hw⟩ := suffix (hl i) (hl j) hs hs hi hj h
    exact unique_gap C.left C.right hc hw ht
  obtain ⟨t,ht,hw⟩ := suffix (hl j) (hl i) hs hs hj hi h
  exact (unique_gap C.left C.right hc hw ht).symm

end Return

end PMix.Fixed
