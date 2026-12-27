module
public import Revision.VTop

/-! A simultaneous identity return downstairs lifts to a vertical element upstairs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function



open Drive
variable {A : Type} [Monoid A] [TopologicalSpace A]
    {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {T : System X} [Fact (Distal T)] {S : System Y} {π : X → Y} {a b : A}

theorem vertical_lift (hp : Continuous π) (ht : ∀ i x, π (T i x) = S i (π x))
    (h : (b,(1:E S)) ∈ links a S) :
    ∃ p : vertical T π, (b,p.val) ∈ links a T := by
  let D (k : ℕ) := Prod.mk b ⁻¹' closure (tail a T k) ∩ (vertical T π : Set (E T))
  have hv : IsClosed (vertical T π : Set (E T)) :=
    (isCompact_iff_compactSpace.mpr (vertical_compact T π hp)).isClosed
  have hc (k) : IsClosed (D k) :=
    (isClosed_closure.preimage (continuous_const.prodMk continuous_id)).inter hv
  have hn (k) : (D k).Nonempty := by
    let L := {z : (A × E S) × E T | (z.1.1,z.2) ∈ closure (tail a T k) ∧
      ∀ x, π (z.2.val x) = z.1.2.val (π x)}
    have hl : IsClosed L := by
      change IsClosed ((fun z : (A × E S) × E T => (z.1.1,z.2)) ⁻¹' closure (tail a T k) ∩
        {z | ∀ x, π (z.2.val x) = z.1.2.val (π x)})
      apply IsClosed.inter (isClosed_closure.preimage ((continuous_fst.comp continuous_fst).prodMk
        continuous_snd))
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq
        (hp.comp ((continuous_apply x).comp ((em T).continuous.comp continuous_snd)))
        ((continuous_apply _).comp ((em S).continuous.comp (continuous_snd.comp continuous_fst)))
    have he : (b,(1:E S)) ∈ Prod.fst '' L := by
      refine closure_minimal ?_ (isClosedMap_fst_of_compactSpace _ hl) (Set.mem_iInter.mp h k)
      rintro _ ⟨m,hm,rfl⟩
      exact ⟨((a^m,step S m),step T m),⟨subset_closure ⟨m,hm,rfl⟩,ht m⟩,rfl⟩
    obtain ⟨⟨z,p⟩,hh,he⟩ := he
    change z = (b,1) at he
    subst z
    exact ⟨p,hh⟩
  have hs : Antitone D := fun _ _ h =>
    Set.inter_subset_inter (Set.preimage_mono
      (closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr h)))) Set.Subset.rfl
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D
    (fun i j => ⟨max i j,hs (le_max_left _ _),hs (le_max_right _ _)⟩)
    hn (fun k => (hc k).isCompact) hc
  exact ⟨⟨p,(Set.mem_iInter.mp hp 0).2⟩,Set.mem_iInter.mpr fun k => (Set.mem_iInter.mp hp k).1⟩

end Katznelson.Hull
end
