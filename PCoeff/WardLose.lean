module

public import PCoeff.WardWin

/-! # Reverse propagation on the row carrying the moved label -/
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


theorem Ward.lose (h : Ward (q.losing e.side) (q.winning e.side) Y i d)
    (he : Step p e q) (hp : p.Valid) (hs : WidthStep e x Y) (hi : d ≤ Y i) :
    Ward (p.losing e.side) (p.winning e.side) x i d := by
  intro m hm
  have ha : Whole (p.losing e.side) := hp.losing _
  have hb : Whole (p.winning e.side) := hp.winning _
  have hn : m ≠ e.loser := by
    intro he'
    rw [he',lose_pre he hp hs] at hm
    exact (ha.strict hs.1 i).ne hm.symm
  have H := he.cuts hp hs
  have hl := hs.2.2.2 _ (Ne.symm he.1)
  by_cases hw : m = e.winner
  · subst m
    have h₁ : d ≤ Y e.loser := by
      by_cases hi' : i = e.loser
      · rwa [← hi']
      refine (h e.loser ?_).1
      rw [tip,H.moved,H.lose _ hi',hl]
      unfold tip at hm
      linarith only [hs.2.2.1,hm]
    refine ⟨h₁.trans (grow hs),?_⟩
    intro _ n he'
    rw [ha.unique hs.1 (he'.trans (lose_pre he hp hs).symm),← hl]
    exact h₁
  have hg : tip (q.losing e.side) Y m = position (p.losing e.side) x i := by
    rw [tip,H.lose _ hn,hs.2.2.2 _ hw]
    exact hm
  refine ⟨le_trans ?_ (width_le hs m),fun he' ↦
    (hw (hb.unique hs.1 (he'.trans (win_pre he hp hs).symm))).elim⟩
  by_cases hi' : i = e.loser
  · subst i
    rw [H.lose_tail] at hg
    exact (h.facing he hp hs).2 _ hg
  exact (h m (hg.trans (H.lose _ hi').symm)).1

end Strand

end Hinge

end Prism
end PMix.Fixed
