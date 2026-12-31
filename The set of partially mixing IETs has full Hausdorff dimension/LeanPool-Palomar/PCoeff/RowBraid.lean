module

public import PCoeff.RowBranchEdge
public import PCoeff.RowBranchLoad
public import PCoeff.RowTranslate

/-! # Synchronized schedules on the two corresponding branches -/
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
variable {j o : ℕ} {g v : Fin k → ℝ} {e : ℝ}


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

namespace RowArc

variable (h : SplitPair (p.iet x) P Q m n L c A B) (hl : Link p x P Q m n)
include h hl


theorem SplitPair.braided (hx : ∀ i, 0 < x i) (hr : p.bottom = p.top.reverse)
    (hL : L = ∑ i, x i) (i : Fin k) :
    Braided (branch p x hx i) (p.jump x i) P Q A B (seats (p.iet x) P Q m n) := by
  have hp := hl.valid.1
  have hinj : InjOn (p.iet x) (Ico 0 L) := by rw [hL]; exact hp.iet_injOn hx
  constructor
  · intro t ht
    obtain ⟨ha,hb⟩ := half_branch hp hx hr hL ht
    exact h.branch_load hl ha hb ⟨ht.1.le,ht.2⟩
  · intro t ht
    obtain ⟨ha,hb,he⟩ := open_branch hp hx hr hL ht
    rw [he,h.left]
    exact h.low.transport hinj ha hb (not_zero _) _
  · intro t ht
    obtain ⟨ha,hb,he⟩ := open_branch hp hx hr hL ht
    rw [he,h.right]
    exact h.high.transport hinj ha hb (not_length _) _
  intro t ht hh
  obtain ⟨ha,_,he⟩ := open_branch hp hx hr hL ht
  rw [he]
  exact h.translate ha hh

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
