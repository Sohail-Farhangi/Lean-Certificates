module
public import Katznelson.Profiles

/-! Section 14. We give the exact three conclusions as a reduction
to the single closed-profile existence assertion. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Filter Topology Set Function TopologicalSpace
variable {R : Set ℕ} {P : Set Profile}

theorem Necessary.test {Q : Type → Prop} (h : Necessary R P)
    (avoid : ∀ A : Type, Q A → (P ↪ A) → False) : TestClass Q R := by
  intro X t c m a b ne T hm hq
  by_contra hbad
  obtain ⟨e⟩ := h T hm hbad
  exact avoid _ hq e

theorem Binary.Avoids.no_test {Y : Binary} (h : Y.Avoids R) {Q : Type → Prop}
    (hQ : Q Y.act.Boundary) : ¬ TestClass Q R :=
  fun h' => h.2 (h' Y.act Y.minimal hQ Y.one Y.clopen.isOpen h.1)

theorem Binary.Avoids.no_top {Y : Binary} (h : Y.Avoids R) : ¬ TopRec R :=
  fun h' => h.2 (h' Y.act Y.minimal Y.one Y.clopen.isOpen h.1)

theorem consecutive (h : Prescription) (n : ℕ) :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRn n R ∧ ¬ TRn (n+1) R ∧
      ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Fin (n+1) ≃ Y.act.Boundary) := by
  obtain ⟨R,h0,hmin,Y,hy,⟨e⟩⟩ := h (finiteProfiles n) (range_nonempty _)
    (finite_range _).isClosed
  let g := (finEq n).trans e.toEquiv
  refine ⟨R,h0,hmin.test (Q := fun A => Nonempty (A ↪ Fin n)) ?_,
    hy.no_test (Q := fun A => Nonempty (A ↪ Fin (n+1))) ⟨g.symm.toEmbedding⟩,Y,hy,⟨g⟩⟩
  rintro A ⟨f⟩ j
  have hcard := Fintype.card_le_of_injective _ (((finEq n).toEmbedding.trans j).trans f).injective
  simp only [Fintype.card_fin] at hcard
  omega

theorem finite_countable (h : Prescription) :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRfin R ∧ ¬ TRcount R ∧
      ∃ Y : Binary, Y.Avoids R ∧ ∃ e : ℕ ≃ Y.act.Boundary,
        Tendsto e atTop (𝓝 (e 0)) := by
  obtain ⟨R,h0,hmin,Y,hy,⟨e⟩⟩ := h limitProfiles (range_nonempty _) limit_closed
  let g := limEq.trans e.toEquiv
  have hc : Countable Y.act.Boundary := g.symm.injective.countable
  refine ⟨R,h0,hmin.test (Q := Finite) ?_,hy.no_test (Q := Countable) hc,Y,hy,g,?_⟩
  · intro A ha j
    have : Finite A := ha
    have hf : Finite ℕ := Finite.of_injective _ (limEq.toEmbedding.trans j).injective
    exact _root_.not_finite ℕ
  · exact (e.continuous.tendsto _).comp limEq_tendsto

def HasContinuumWitnesses (R : Set ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] (T : System X),
    T.Minimal → ¬ T.Recurrent R → Nonempty (Profile ≃ T.Boundary)

theorem countable_continuum (h : Prescription) :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRcount R ∧ ¬ TopRec R ∧ HasContinuumWitnesses R ∧
      ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Profile ≃ₜ Y.act.Boundary) := by
  obtain ⟨R,h0,hmin,Y,hy,⟨e⟩⟩ := h univ univ_nonempty isClosed_univ
  refine ⟨R,h0,hmin.test (Q := Countable) ?_,hy.no_top,?_,Y,hy,⟨(Homeomorph.Set.univ Profile).symm.trans e⟩⟩
  · intro A hA j
    have : Countable A := hA
    exact uncountable_profiles ((Equiv.Set.univ Profile).symm.toEmbedding.trans j).injective.countable
  · intro X τ c m a b ne T hm hnr
    obtain ⟨j⟩ := hmin T hm hnr
    obtain ⟨k⟩ := embeds_profiles T.Boundary
    exact Embedding.antisymm ((Equiv.Set.univ Profile).symm.toEmbedding.trans j) k

end Katznelson
end
