module
public import Revision.XTThreshold
public import Katznelson.TheoremB

/-! §1.6. Conditional implications of Conjecture 1.2, and its unconditional singleton case. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper.Threshold
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Lifting

theorem lower_bound (h : conjecture1_2) : Prescription := by
  intro P hne hc
  obtain ⟨R,h0,hm,hr⟩ := h P hne hc
  exact ⟨R,h0,necessary hm,hr⟩

theorem singleton (P : Set Profile) (hne : P.Nonempty) (hs : P.Subsingleton) :
    ∃ R : Set ℕ, 0 ∉ R ∧ Multiple P R ∧ Realization P R := by
  obtain ⟨R,h0,_,hr⟩ := Katznelson.theoremB P hne hs.finite.isClosed
  exact ⟨R,h0,vacuous hs R,hr⟩

theorem finite_consequence (h : conjecture1_2) (n : ℕ) :
    ∃ R : Set ℕ, 0 ∉ R ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
        [MeasurableSpace X] [BorelSpace X] [Nonempty X] (T : System X), T.Minimal →
        Nonempty (T.Boundary ↪ Fin n) → OpenReturns R T) ∧
      ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Fin (n+1) ≃ Y.act.Boundary) := by
  obtain ⟨R,h0,hm,Y,hy,⟨e⟩⟩ := h (finiteProfiles n) (Set.range_nonempty _)
    (Set.finite_range _).isClosed
  refine ⟨R,h0,?_,Y,hy,⟨(finEq n).trans e.toEquiv⟩⟩
  rintro X _ _ _ _ _ _ T ht ⟨i⟩
  apply hm T ht
  rintro ⟨j⟩
  have hc := Fintype.card_le_of_injective _ (((finEq n).toEmbedding.trans j).trans i).injective
  simp only [Fintype.card_fin] at hc
  omega

end Katznelson.Paper.Threshold
end
