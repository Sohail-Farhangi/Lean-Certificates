module

public import PCoeff.TideInside

/-! # Tracking the new left edge of every top interval -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


theorem keep (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hi : ¬(e.side = Side.bottom ∧ i = e.loser)) (d : ℝ) :
    frontPart q.top y i d ⊆ frontPart p.top x i d := by
  have h := he.cuts hp hw
  have ha : position p.top x i = position q.top y i := by
    symm
    cases hs : e.side with
    | top => simpa [hs,Rows.winning] using h.win i
    | bottom => simpa [hs,Rows.losing] using h.lose i (fun hh ↦ hi ⟨hs,hh⟩)
  have hl : y i ≤ x i := by
    by_cases h' : i = e.winner
    · rw [h',hw.2.2.1]
      exact sub_le_self _ (hw.1 _).le
    exact (hw.2.2.2 i h').le
  rw [frontPart,frontPart,piece,piece,ha]
  exact inter_subset_inter (Ico_subset_Ico_right (by gcongr)) (Set.Subset.refl _)

theorem move (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hs : e.side = Side.bottom) (ha : a ∈ frontPart q.top y e.loser d) :
    a ∈ piece p.top x e.winner ∧ p.iet x a ∈ frontPart p.top x e.loser d := by
  have h := he.cuts hp hw
  have ht := split_lose h hw he.1
  have hm := h.moved
  have hl := h.lose_tail
  have hb := h.win_tail
  simp only [moved,hs,Rows.losing,Rows.winning] at ht hm hl hb
  have hi : a ∈ piece p.top x e.winner := ht.symm ▸ Or.inr ha.1
  refine ⟨hi,?_⟩
  rw [hp.iet_apply hw.1 hi]
  have ha₁ := ha.1.1
  have ha₂ := ha.1.2
  have ha₃ : a < position q.top y e.loser + d := ha.2
  change a < position q.top y e.loser + y e.loser at ha₂
  rw [hw.2.2.2 _ he.1.symm] at ha₂
  exact ⟨⟨by linarith,by linarith⟩,by rw [mem_Iio]; linarith⟩

end Tide
end RankBand
end PMix.Fixed
