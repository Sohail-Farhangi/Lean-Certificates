module

public import PCoeff.OarObstruction

/-! # Induction over gaps of a finite subset of the line -/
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


theorem walk (A : Finset ℝ) (h : ℝ → Prop) (ht : t ≤ u) (ha : h t)
    (hs : ∀ r s, t ≤ r → r < s → s ≤ u → (∀ z ∈ A, r < z → s ≤ z) → h r → h s) :
    h u := by
  have step (n : ℕ) (s : ℝ) (hl : t ≤ s) (hr : s ≤ u)
      (hc : (A.filter (fun z ↦ t < z ∧ z < s)).card ≤ n) : h s := by
    induction n generalizing s with
    | zero =>
      rcases hl.eq_or_lt with rfl|hl
      · exact ha
      refine hs t s le_rfl hl hr ?_ ha
      intro z hz h₀
      by_contra! hn
      have hi := Finset.card_pos.mpr (show (A.filter (fun z ↦ t < z ∧ z < s)).Nonempty from
        ⟨z,Finset.mem_filter.mpr ⟨hz,h₀,hn⟩⟩)
      omega
    | succ n ih =>
      rcases hl.eq_or_lt with rfl|hl
      · exact ha
      let S := A.filter (fun z ↦ t < z ∧ z < s)
      by_cases he : S.Nonempty
      · obtain ⟨r,h₁,h₂⟩ := S.exists_max_image id he
        obtain ⟨_,h₃,h₄⟩ := Finset.mem_filter.mp h₁
        apply hs r s h₃.le h₄ hr
        · intro z hz hz'
          exact le_of_not_gt fun h' ↦ hz'.not_ge (h₂ z (Finset.mem_filter.mpr
            ⟨hz,h₃.trans hz',h'⟩))
        apply ih r h₃.le (h₄.le.trans hr)
        have hd : A.filter (fun z ↦ t < z ∧ z < r) ⊂ S := by
          constructor
          · intro z hz
            obtain ⟨hz,hz',hz''⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hz,hz',hz''.trans h₄⟩
          intro hh
          exact (lt_irrefl r) (Finset.mem_filter.mp (hh h₁)).2.2
        exact Nat.le_of_lt_succ ((Finset.card_lt_card hd).trans_le hc)
      apply hs t s le_rfl hl hr _ ha
      intro z hz hz'
      exact le_of_not_gt fun h' ↦ he ⟨z,Finset.mem_filter.mpr ⟨hz,hz',h'⟩⟩
  exact step _ u ht le_rfl le_rfl

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
