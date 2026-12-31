module

public import PCoeff.WardTips

/-! # Reverse propagation on the winning row -/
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

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}


theorem Ward.win (h : Ward (q.winning e.side) (q.losing e.side) Y i d)
    (he : Step p e q) (hp : p.Valid) (hs : WidthStep e x Y) :
    Ward (p.winning e.side) (p.losing e.side) x i d := by
  intro m hm
  have ha : Whole (p.winning e.side) := hp.winning _
  have hb : Whole (p.losing e.side) := hp.losing _
  have hn : m ≠ e.winner := by
    rintro rfl
    exact (ha.strict hs.1 i).ne (hm.symm.trans (win_pre he hp hs))
  have H := he.cuts hp hs
  have ht : d ≤ Y m := (h m (by rw [tip,H.win,H.win,hs.2.2.2 _ hn]; exact hm)).1
  refine ⟨ht.trans (width_le hs m),?_⟩
  intro hh n h'
  have h₁ := ha.unique hs.1 (h'.trans (win_pre he hp hs).symm)
  have h₂ := hb.unique hs.1 (hh.trans (lose_pre he hp hs).symm)
  rw [h₁]
  rw [h₂] at ht
  exact ht.trans (grow hs)

theorem Ward.facing (h : Ward (q.losing e.side) (q.winning e.side) Y e.loser d)
    (he : Step p e q) (hp : p.Valid) (hs : WidthStep e x Y) :
    d ≤ Y e.winner ∧ ∀ n, tip (q.losing e.side) Y n = ∑ j, Y j → d ≤ Y n := by
  have H := h _ (linked he hp hs)
  exact ⟨H.1,H.2 (win_post he hp hs)⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
