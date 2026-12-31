module

public import PCoeff.LoomAction

/-! # Advancing the ordered list across one change -/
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


theorem Splice.mem (h : Splice t y X Y) (a : ℝ) : a ∈ Y ↔ a = y ∨ a ∈ X := by
  obtain ⟨H,K,_,rfl,rfl⟩ := h
  simp only [List.mem_append,List.mem_cons]
  tauto

theorem room_step (h : Legal A B q) (h₀ : Room A B t X)
    (ht : t < u) (hg : Gap (A ∪ B) t u)
    (ha : t ∈ A → Splice (q t) t X Y)
    (hb : t ∈ B → Splice (q t) y Y X)
    (hc : t ∉ A → t ∉ B → X = Y) :
    Room A B u Y := by
  have hs := prefix_step (hg.subset Finset.subset_union_left) ht (fun _ ↦ 1)
  have hs' := prefix_step (hg.subset Finset.subset_union_right) ht (fun _ ↦ 1)
  have hv := h₀.1
  unfold load tally at hv
  rw [Room,load,tally,tally,hs,hs']
  by_cases hA : t ∈ A
  · have hB := Finset.disjoint_left.mp h.apart hA
    rw [ite_eq_left hA,ite_eq_right hB,(ha hA).size,Nat.cast_succ]
    refine ⟨by linarith only [hv],?_⟩
    intro a ha'
    rcases ((ha hA).mem a).mp ha' with rfl|he
    · exact ht
    exact (h₀.2 _ he).trans ht
  rw [ite_eq_right hA]
  by_cases hB : t ∈ B
  · rw [ite_eq_left hB]
    rw [(hb hB).size,Nat.cast_succ] at hv
    exact ⟨by linarith only [hv],
      fun a h' ↦ (h₀.2 a (((hb hB).mem a).mpr (Or.inr h'))).trans ht⟩
  rw [ite_eq_right hB,← hc hA hB]
  exact ⟨by linarith only [hv],fun a h' ↦ (h₀.2 a h').trans ht⟩

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
