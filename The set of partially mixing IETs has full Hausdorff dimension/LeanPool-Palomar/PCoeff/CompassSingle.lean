module

public import PCoeff.CompassClip

/-! # A single contribution from the branch containing the left endpoint -/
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


def branch (p : Rows (Fin k)) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (i : Fin k) : Span :=
  ⟨position p.top x i,position p.top x i + x i,lt_add_of_pos_right _ (hx i)⟩

def Wall (P Q : Span) (L : ℝ) (O : Span) :=
  ¬ CrossesAt P Q L O.lo ∧ ¬ CrossesAt P Q L O.hi

def frame (P : Span) (L : ℝ) : Prop := 0 ≤ P.lo ∧ P.hi ≤ L

theorem clip_single (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hl : L = ∑ i, x i) (hf : frame P L)
    (hw : ∀ i, Wall P Q L (branch p x hx i)) :
    ∑ i, clipEarn p x L (branch p x hx i) P Q = earn p x L P Q := by
  rw [Finset.sum_congr rfl (fun i _ ↦ clip_earn (hw i).1 (hw i).2 p x)]
  by_cases hm : P.meets Q L
  · have ha : P.atLeft Q L ∈ base x := by
      refine ⟨hf.1.trans (le_max_left ..),?_⟩
      rw [← hl]
      exact (Span.crosses hm).trans_le ((min_le_left ..).trans hf.2)
    obtain ⟨i,hi⟩ := hp.top_cover ha
    rw [Finset.sum_eq_single i]
    · exact ite_eq_left hi
    · intro j _ hj
      exact ite_eq_right (fun h ↦ hj (piece_unique hx h hi (hp.2.2 j).1 (hp.2.2 i).1))
    simp
  simp [earn,hm]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
