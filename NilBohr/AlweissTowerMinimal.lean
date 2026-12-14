module

public import NilBohr.AlweissTowerDefs

/-!
# Minimal orbit models inside a tower

A minimal subsystem below the given point always lifts to a minimal
subsystem upstairs through the given point. Choose any minimal subsystem
over the one below, then translate it in the circle direction.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

open Function Set ClopenCorrespondence

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A minimal subsystem presented by an embedding. -/
structure Submodel (R : Z ≃ₜ Z) (T : X ≃ₜ X) (g : Z → X) : Prop where
  minimal : ForwardMinimal R
  cont : Continuous g
  inj : Injective g
  intertwines : Semiconj g R T

/-- Pass to the image, taking account of all possible coincidences. -/
theorem minimal_image (R : Z ≃ₜ Z) (hR : ForwardMinimal R) (S : Y ≃ₜ Y)
    {q : Z → Y} (hq : Continuous q) (hs : Semiconj q R S) :
    ∃ S' : range q ≃ₜ range q, Submodel S' S Subtype.val ∧
      Semiconj (rangeFactorization q) R S' := by
  have he : range q = S ⁻¹' range q := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨R z, hs z⟩
    · rintro ⟨z, hz⟩
      refine ⟨R.symm z, S.injective ?_⟩
      rw [← hs, R.apply_symm_apply, hz]
  let S' := S.sets he
  have h' : Semiconj (rangeFactorization q) R S' := fun z => Subtype.ext (hs z)
  refine ⟨S', ⟨?_, continuous_subtype_val, Subtype.val_injective, fun _ => rfl⟩, h'⟩
  intro y U hu hne
  obtain ⟨z, hz⟩ := rangeFactorization_surjective y
  obtain ⟨u, hu'⟩ := hne
  obtain ⟨v, hv⟩ := rangeFactorization_surjective u
  obtain ⟨n, hn, h⟩ := hR z _ (hu.preimage hq.rangeFactorization) ⟨v, show rangeFactorization q v ∈ U by rwa [hv]⟩
  refine ⟨n, hn, ?_⟩
  change rangeFactorization q (R^[n] z) ∈ U at h
  rwa [h'.iterate_right n z, hz] at h

/-- Every point of a circle tower belongs to a compact minimal subsystem. -/
theorem CircleTower.minimal_model {k : ℕ} {T : X ≃ₜ X} (h : CircleTower k X T)
    [instc : CompactSpace X] [instt : T2Space X] (x : X) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (R : Z ≃ₜ Z) (g : Z → X), Submodel R T g ∧ ∃ z, g z = x := by
  revert instc instt x
  induction h with
  | base T =>
    intro _ _ x
    refine ⟨_, inferInstance, inferInstance, inferInstance, T, id,
      ⟨?_, continuous_id, injective_id, fun _ => rfl⟩, x, rfl⟩
    intro z U _ hne
    obtain ⟨u, hu⟩ := hne
    exact ⟨1, by decide, Subsingleton.elim u (T^[1] z) ▸ hu⟩
  | @step k X Y _ _ _ _ T S h _ ih =>
    intro _ _ x
    obtain ⟨p, τ, hp, hs, hτ, h0, hadd, ht, hf⟩ := h
    obtain ⟨Z, _, _, _, R, g, hg, z, hz⟩ := ih (p x)
    have hsemi : Semiconj p T S := hs
    have hr : IsClosed (range g) := isCompact_range hg.cont |>.isClosed
    have hsub : closure (range fun n : ℕ => T^[n+1] x) ⊆ p ⁻¹' range g := by
      apply closure_minimal _ (hr.preimage hp)
      rintro _ ⟨n, rfl⟩
      refine ⟨R^[n+1] z, ?_⟩
      rw [hg.intertwines.iterate_right, hz, hsemi.iterate_right]
    obtain ⟨M, hm, hc, hne, U, huv, hu⟩ := orbit_subsystem T x
    let : CompactSpace M := isCompact_iff_compactSpace.mp hc.isCompact
    have hpx : p x ∈ p '' M := by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨w, hw⟩ := hsub (hm ha)
      by_contra he
      have hopen := (hc.isCompact.image hp).isClosed.isOpen_compl.preimage hg.cont
      obtain ⟨n, _, hn⟩ := hg.minimal w _ hopen ⟨z, show g z ∉ p '' M by rwa [hz]⟩
      have hmem := (U^[n] (⟨a,ha⟩ : M)).property
      rw [huv.iterate_right] at hmem
      apply hn
      refine ⟨_, hmem, ?_⟩
      rw [hg.intertwines.iterate_right, hw, hsemi.iterate_right]
    obtain ⟨a, ha, he⟩ := hpx
    obtain ⟨u, hux⟩ := hf a x he
    have hl (y : X) : τ (-u) (τ u y) = y := by rw [← hadd, neg_add_cancel, h0]
    have hi : Injective (τ u) := LeftInverse.injective hl
    have hcont : Continuous (τ u) := hτ.comp (continuous_const.prodMk continuous_id)
    refine ⟨M, inferInstance, inferInstance, inferInstance, U, τ u ∘ Subtype.val,
      ⟨hu, hcont.comp continuous_subtype_val, hi.comp Subtype.val_injective, ?_⟩,
      ⟨a,ha⟩, hux⟩
    intro b
    exact (congrArg (τ u) (huv b)).trans (ht u b.val)

end NilBohr.Alweiss
