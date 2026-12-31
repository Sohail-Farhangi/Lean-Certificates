module

public import PCoeff.ThreadFront
public import PCoeff.ThreadPeel

/-! # No alternative indecomposable coloring with equal absolute data -/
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


theorem Pair.descend (hc : Pair p C) (hr : Standard r) (hs : Solitary r)
    (h : Reach r p) (hz : ∀ o, 0 < height p z o) :
    ∃ q D, Reach p q ∧ Pair q D ∧ amount D < amount C := by
  obtain ⟨i,hi⟩ := hc.active
  obtain ⟨_,ha⟩ := standard_arena hr
  obtain ⟨p',_,⟨_,hg,_⟩,hg'⟩ := ha.showAt p h i
  obtain ⟨u,hu,h₁,h₂⟩ := hc.opening (h.valid hr.1) hg (Ink.meets_of_ends hg' hi)
  have hv := (chain h hu).valid hr.1
  obtain ⟨l,hl⟩ := hu
  have hh (j) : 0 < height u (undo l z) j := by
    rw [undo_height hl (h.valid hr.1)]
    exact (hz j).trans_le (Traverse.Bank.increase l _ hz j)
  obtain ⟨v',a,b,hv',hg',he,hi,hj,hk⟩ := h₁.front hv (hs _ (chain h ⟨l,hl⟩)) hh h₂
  obtain ⟨q,D,hq,hD,hd⟩ := hg'.reduce (hv'.valid hv) he hi hj hk
  exact ⟨q,D,chain ⟨l,hl⟩ (chain hv' hq),hD,hd⟩

end Thread

end Hinge

end Prism
end PMix.Fixed
