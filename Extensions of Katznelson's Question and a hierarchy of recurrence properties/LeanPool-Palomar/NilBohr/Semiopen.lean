module

public import NilBohr.ClopenDefinitions
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Images of open sets under factors of minimal systems

A finite covering by translates of a closed neighborhood shows that the
image of a nonempty open set has nonempty interior. Applying this observation
to the open set of starting points of an orbit segment proves that the
same difference works for the interior of the image.
-/

@[expose] public section

namespace NilBohr

open Function Set

namespace Semiopen

theorem iterate_open {Y : Type*} [TopologicalSpace Y] (R : Y ≃ₜ Y) (n : ℕ) :
    IsOpenMap ((R : Y → Y)^[n]) := by
  induction n with
  | zero => exact IsOpenMap.id
  | succ n ih => exact ih.comp R.isOpenMap

/-- Finitely many closed sets with empty interiors miss a point of every
nonempty open set. -/
theorem finite_avoidance {Y : Type*} [TopologicalSpace Y] (A : ℕ → Set Y)
    (hc : ∀ n, IsClosed (A n)) (he : ∀ n, ¬ (interior (A n)).Nonempty)
    (s : Finset ℕ) (W : Set Y) (ho : IsOpen W) (hw : W.Nonempty) :
    ∃ y ∈ W, ∀ n ∈ s, y ∉ A n := by
  induction s using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨y, hy⟩ := hw
    exact ⟨y, hy, by simp⟩
  | @insert n s _ ih =>
    have hne : (W ∩ (A n)ᶜ).Nonempty := by
      by_contra hn
      have hsub : W ⊆ A n := fun y hy => by
        by_contra hy'
        exact hn ⟨y, hy, hy'⟩
      exact he n (hw.mono (interior_maximal hsub ho))
    obtain ⟨y, ⟨hy, hyn⟩, hys⟩ := ih _ (ho.inter (hc n).isOpen_compl) hne
    refine ⟨y, hy, ?_⟩
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact hyn
    · exact hys m h

end Semiopen

/-- The factor map of a compact minimal system is semi-open. -/
theorem nonempty_interior_factor_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [RegularSpace X] [T2Space Y]
    (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y) (hc : Continuous π)
    (hs : Function.Surjective π) (he : Function.Semiconj π T R) (hm : ForwardMinimal T)
    (U : Set X) (ho : IsOpen U) (hne : U.Nonempty) : (interior (π '' U)).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨K, hk, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
  have hki : (interior K).Nonempty := ⟨x, mem_interior_iff_mem_nhds.mpr hk⟩
  let V (n : ℕ) := ((T : X → X)^[n]) ⁻¹' interior K
  have hV : (univ : Set X) ⊆ ⋃ n, V n := by
    intro z _
    obtain ⟨n, _, hn⟩ := hm z _ isOpen_interior hki
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V
    (fun n => isOpen_interior.preimage (T.continuous.iterate n)) hV
  let A (n : ℕ) := ((R : Y → Y)^[n]) ⁻¹' (π '' K)
  have hA (n : ℕ) : IsClosed (A n) :=
    (hclosed.isCompact.image hc).isClosed.preimage (R.continuous.iterate n)
  by_contra hbad
  have heA (n : ℕ) : ¬ (interior (A n)).Nonempty := by
    rintro ⟨y, hy⟩
    have hy' : R^[n] y ∈ interior (π '' K) :=
      (Semiopen.iterate_open R n).interior_preimage_subset_preimage_interior hy
    exact hbad ⟨_, interior_mono (image_mono hsub) hy'⟩
  obtain ⟨y, _, hy⟩ := Semiopen.finite_avoidance A hA heA F univ isOpen_univ
    ⟨π x, mem_univ _⟩
  obtain ⟨z, rfl⟩ := hs y
  obtain ⟨n, hn, hz⟩ := mem_iUnion₂.mp (hF (mem_univ z))
  exact hy n hn ⟨T^[n] z, interior_subset hz, he.iterate_right n z⟩

/-- A return of an open set upstairs gives a return of the interior of
its image downstairs, with precisely the same common difference. -/
theorem multipleReturns_image_interior {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace.MetrizableSpace Y] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y)
    (hc : Continuous π) (hs : Function.Surjective π) (he : Function.Semiconj π T R)
    (hm : ForwardMinimal T) (U : Set X) (ho : IsOpen U) (ℓ : ℕ) :
    multipleReturns T U ℓ ⊆ multipleReturns R (interior (π '' U)) ℓ := by
  rintro d ⟨hd, x, hx⟩
  let W := ⋂ j ∈ Finset.range (ℓ + 1), ((T : X → X)^[j*d]) ⁻¹' U
  have hW : IsOpen W :=
    isOpen_biInter_finset fun j _ => ho.preimage (T.continuous.iterate _)
  have hxW : x ∈ W :=
    mem_iInter₂.mpr fun j hj => hx j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨y, hy⟩ := nonempty_interior_factor_image T R π hc hs he hm W hW ⟨x, hxW⟩
  refine ⟨hd, y, fun j hj => ?_⟩
  have him : π '' W ⊆ ((R : Y → Y)^[j * d]) ⁻¹' (π '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨T^[j * d] z, mem_iInter₂.mp hz j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
      he.iterate_right (j * d) z⟩
  exact (Semiopen.iterate_open R (j * d)).interior_preimage_subset_preimage_interior
    (interior_mono him hy)

end NilBohr
