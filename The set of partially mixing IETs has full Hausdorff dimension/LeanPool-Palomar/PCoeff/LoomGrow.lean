module

public import PCoeff.LoomTip

/-! # Slots and counts in the enlarged family -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

variable {w : Bool}


def expand (w : Bool) (P : Span) (A B : Finset ℝ) (q : ℝ → ℝ) (t : ℝ) :=
  if t = P.lo ∨ t = P.hi then outside w (load A B t) else q t + drift w P t

def grow (w : Bool) (P : Span) (ξ : ℝ → List ℝ) (t : ℝ) := addTip w P t (ξ t)

def stretch (P : Span) (o : ℝ → ℝ) (t : ℝ) := if t = P.hi then P.lo else o t

structure Fresh (P : Span) (A B : Finset ℝ) : Prop where
  lo : P.lo ∉ A ∪ B
  hi : P.hi ∉ A ∪ B

theorem Fresh.mass (h : Fresh P A B) (t : ℝ) :
    load (insert P.lo A) (insert P.hi B) t =
      load A B t + band P.hi (P.hi-P.lo) t := by
  have hm : P.lo ∉ A := fun hh ↦ h.lo (Finset.mem_union_left _ hh)
  have hn : P.hi ∉ B := fun hh ↦ h.hi (Finset.mem_union_right _ hh)
  unfold load tally
  rw [prefix_insert hm,prefix_insert hn,band,sub_sub_cancel,probe,probe]
  ring

theorem Fresh.size (h : Fresh P A B) (hr : Record A B q ξ o) (w : Bool) (t : ℝ) :
    ((grow w P ξ t).length:ℝ) = load (insert P.lo A) (insert P.hi B) t := by
  rw [h.mass,drift_eq,grow,addTip]
  split <;> simp only [tip_size,hr.size,add_zero]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
