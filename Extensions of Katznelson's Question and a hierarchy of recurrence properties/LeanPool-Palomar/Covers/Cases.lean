module
public import Covers.ElevenCover
public import Katznelson.PrintedSteps

/-! All three applications of the eleven-translate theorem, with the covering conclusion on the realizing witness. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Routing Filter Topology Set Function Eleven.Tempo

theorem bounded_finite (n : ℕ) :
    ∃ R : Set ℕ, 0 ∉ R ∧
      TRn n R ∧ ¬ TRn (n+1) R ∧
      ∃ Y : Binary, Y.Avoids R ∧ ElevenHits Y ∧ Nonempty (Fin (n+1) ≃ Y.act.Boundary) := by
  obtain ⟨R,h0,hmin,Y,hy,h11,⟨e⟩⟩ := Eleven.Tempo.complete (finiteProfiles n) (Set.range_nonempty _) (Set.finite_range _).isClosed
  let g := (finEq n).trans e.toEquiv
  refine ⟨R,h0,hmin.test (Q := fun A => Nonempty (A ↪ Fin n)) ?_,
    hy.no_test (Q := fun A => Nonempty (A ↪ Fin (n+1))) ⟨g.symm.toEmbedding⟩,Y,hy,h11,⟨g⟩⟩
  rintro A ⟨f⟩ j
  have hcard := Fintype.card_le_of_injective _ (((finEq n).toEmbedding.trans j).trans f).injective
  simp only [Fintype.card_fin] at hcard
  omega

theorem bounded_limit :
    ∃ R : Set ℕ, 0 ∉ R ∧
      TRfin R ∧ ¬ TRcount R ∧
      ∃ Y : Binary, Y.Avoids R ∧ ElevenHits Y ∧ ∃ e : ℕ ≃ Y.act.Boundary,
        Tendsto e atTop (𝓝 (e 0)) := by
  obtain ⟨R,h0,hmin,Y,hy,h11,⟨e⟩⟩ := Eleven.Tempo.complete limitProfiles (Set.range_nonempty _) limit_closed
  let g := limEq.trans e.toEquiv
  have hc : Countable Y.act.Boundary := g.symm.injective.countable
  refine ⟨R,h0,hmin.test (Q := Finite) ?_,hy.no_test (Q := Countable) hc,Y,hy,h11,g,?_⟩
  · intro A ha j
    have : Finite A := ha
    have hf : Finite ℕ := Finite.of_injective _ (limEq.toEmbedding.trans j).injective
    exact _root_.not_finite ℕ
  · exact (e.continuous.tendsto _).comp limEq_tendsto

theorem bounded_all :
    ∃ R : Set ℕ, 0 ∉ R ∧
      TRcount R ∧ ¬ TopRec R ∧
      HasContinuumWitnesses R ∧
      ∃ Y : Binary, Y.Avoids R ∧ ElevenHits Y ∧ Nonempty (Profile ≃ₜ Y.act.Boundary) := by
  obtain ⟨R,h0,hmin,Y,hy,h11,⟨e⟩⟩ := Eleven.Tempo.complete Set.univ Set.univ_nonempty isClosed_univ
  refine ⟨R,h0,hmin.test (Q := Countable) ?_,hy.no_top,?_,Y,hy,h11,⟨(Homeomorph.Set.univ Profile).symm.trans e⟩⟩
  · intro A hA j
    have : Countable A := hA
    exact uncountable_profiles ((Equiv.Set.univ Profile).symm.toEmbedding.trans j).injective.countable
  · intro X τ c m a b ne T hm hnr
    obtain ⟨j⟩ := hmin T hm hnr
    obtain ⟨k⟩ := embeds_profiles T.Boundary
    exact Embedding.antisymm ((Equiv.Set.univ Profile).symm.toEmbedding.trans j) k

end Katznelson.Examples
end
