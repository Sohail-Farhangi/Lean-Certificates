module

public import PCoeff.LoomChoice

/-! # Moving a canonical reference path without changing its visits -/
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

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}


theorem slide (h : Walk p l q) (hp : p.Valid) (hw : Widths l x X)
    (hn : (itinerary l w).length = n+1) (hs : position q.top X w + s ∈ piece q.top X w) :
    deck (p.iet x) n (position q.top X w + s) =
      translate (deck (p.iet x) n (position q.top X w)) s := by
  have hc : position q.top X w ∈ piece q.top X w :=
    ⟨le_rfl,lt_add_of_pos_right _ ((h.width_iff.mp hw).1 _)⟩
  funext i
  have hh := h.shift hp hw hc hs (k:=i.val) (by rw [hn]; exact i.isLt.le)
  unfold translate deck
  linarith only [hh]

theorem out_empty (h : March T P d) (hd : 0 < d)
    (hv : Vacant P t b) (ho : P 0 < t-b) : Vacant (T ∘ P) t b := by
  intro i
  change T (P i) ∉ Ico (t-b) t
  induction i using Fin.lastCases with
  | last => rw [h.2]; exact fun he ↦ ho.not_ge (he.1.trans (sub_le_self _ hd.le))
  | cast j => rw [h.1]; exact hv _

end Thread

end Hinge

end Prism
end PMix.Fixed
