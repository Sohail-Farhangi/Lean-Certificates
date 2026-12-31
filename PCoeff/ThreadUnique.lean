module

public import PCoeff.ThreadDescend

/-! # Uniqueness of the visit counts of two compatible primitive cycles -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}


theorem Pair.absurd (hc : Pair p C) (hr : Standard r) (hs : Solitary r)
    (h : Reach r p) (hz : ∀ o, 0 < height p z o) : False := by
  induction hn' : amount C using Nat.strong_induction_on generalizing p C z with
  | h n ih =>
    obtain ⟨q,D,⟨l,hl⟩,hd,hn⟩ := hc.descend hr hs h hz
    refine ih (amount D) (hn.trans_eq hn') hd (chain h ⟨l,hl⟩) (z:=undo l z) ?_ rfl
    intro i
    rw [undo_height hl (h.valid hr.1)]
    exact (hz i).trans_le (Traverse.Bank.increase l _ hz i)

theorem unique (hr : Standard r) (hs : Solitary r) (h : Reach r p)
    (hz : ∀ o, 0 < height p z o) (ha : Agree p C)
    (hf : Solid p (count true C)) (hg : Solid p (count false C))
    (hk : height p (count true C - count false C) = 0) :
    count true C = count false C := by
  by_contra hn
  exact Pair.absurd ⟨ha,fun b ↦ by cases b; exact hg; exact hf,hk,hn⟩ hr hs h hz

end Thread

end Hinge

end Prism
end PMix.Fixed
