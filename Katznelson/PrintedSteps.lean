module
public import Katznelson.PrintedSets

/-! Corollary 20.1 with the specific closed profile sets, lexicographic order and the declared number of retained roles at each stage. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Routing Filter Topology Set Function

theorem printed_finite (n : ℕ) :
    ∃ P : Plan (finiteProfiles n), OrderedSlots P ∧ 0 ∉ exactSet P ∧
      TRn n (exactSet P) ∧ ¬ TRn (n+1) (exactSet P) ∧
      ∃ Y : Binary, Y.Avoids (exactSet P) ∧ Nonempty (Fin (n+1) ≃ Y.act.Boundary) := by
  obtain ⟨P,ho⟩ := ordered_slots (Set.range_nonempty _) (finite_fill n)
  obtain ⟨h0,hmin,Y,hy,⟨e⟩⟩ := exact_prescription P ho (Set.finite_range _).isClosed
  let g := (finEq n).trans e.toEquiv
  refine ⟨P,ho,h0,hmin.test (Q := fun A => Nonempty (A ↪ Fin n)) ?_,
    hy.no_test (Q := fun A => Nonempty (A ↪ Fin (n+1))) ⟨g.symm.toEmbedding⟩,Y,hy,⟨g⟩⟩
  rintro A ⟨f⟩ j
  have hcard := Fintype.card_le_of_injective _ (((finEq n).toEmbedding.trans j).trans f).injective
  simp only [Fintype.card_fin] at hcard
  omega

theorem printed_limit :
    ∃ P : Plan limitProfiles, OrderedSlots P ∧ 0 ∉ exactSet P ∧
      TRfin (exactSet P) ∧ ¬ TRcount (exactSet P) ∧
      ∃ Y : Binary, Y.Avoids (exactSet P) ∧ ∃ e : ℕ ≃ Y.act.Boundary,
        Tendsto e atTop (𝓝 (e 0)) := by
  obtain ⟨P,ho⟩ := ordered_slots (Set.range_nonempty _) limit_fill
  obtain ⟨h0,hmin,Y,hy,⟨e⟩⟩ := exact_prescription P ho limit_closed
  let g := limEq.trans e.toEquiv
  have hc : Countable Y.act.Boundary := g.symm.injective.countable
  refine ⟨P,ho,h0,hmin.test (Q := Finite) ?_,hy.no_test (Q := Countable) hc,Y,hy,g,?_⟩
  · intro A ha j
    have : Finite A := ha
    have hf : Finite ℕ := Finite.of_injective _ (limEq.toEmbedding.trans j).injective
    exact _root_.not_finite ℕ
  · exact (e.continuous.tendsto _).comp limEq_tendsto

theorem printed_all :
    ∃ P : Plan Set.univ, OrderedSlots P ∧ 0 ∉ exactSet P ∧
      TRcount (exactSet P) ∧ ¬ TopRec (exactSet P) ∧
      HasContinuumWitnesses (exactSet P) ∧
      ∃ Y : Binary, Y.Avoids (exactSet P) ∧ Nonempty (Profile ≃ₜ Y.act.Boundary) := by
  obtain ⟨P,ho⟩ := ordered_slots Set.univ_nonempty all_fill
  obtain ⟨h0,hmin,Y,hy,⟨e⟩⟩ := exact_prescription P ho isClosed_univ
  refine ⟨P,ho,h0,hmin.test (Q := Countable) ?_,hy.no_top,?_,Y,hy,⟨(Homeomorph.Set.univ Profile).symm.trans e⟩⟩
  · intro A hA j
    have : Countable A := hA
    exact uncountable_profiles ((Equiv.Set.univ Profile).symm.toEmbedding.trans j).injective.countable
  · intro X τ c m a b ne T hm hnr
    obtain ⟨j⟩ := hmin T hm hnr
    obtain ⟨k⟩ := embeds_profiles T.Boundary
    exact Embedding.antisymm ((Equiv.Set.univ Profile).symm.toEmbedding.trans j) k

end Katznelson.Examples
end
