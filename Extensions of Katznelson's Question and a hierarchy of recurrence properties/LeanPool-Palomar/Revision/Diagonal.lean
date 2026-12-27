module
public import Revision.Identity
public import Revision.Links

/-! Bohr placement gives a link with the identity for any distal action. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {A : Type} [Monoid A] [TopologicalSpace A] [SeparatelyContinuousMul A]
  {X : Type} [MetricSpace X] [CompactSpace X] (a : A) (T : System X)
  [hd : Fact (Drive.Distal T)]

def Placed (a : A) : Prop :=
  ∀ U : Set A, IsOpen U → a ∈ U → ∀ k : ℕ, Bohr {n : ℕ | k ≤ n ∧ a^n ∈ U}

omit [SeparatelyContinuousMul A] hd in
theorem present (ha : Placed a) :
    (Prod.mk a ⁻¹' links a T).Nonempty := by
  let D (k : ℕ) := Prod.mk a ⁻¹' closure (tail a T k)
  have hc (k) : IsClosed (D k) :=
    isClosed_closure.preimage (continuous_const.prodMk continuous_id)
  have hn (k) : (D k).Nonempty := by
    have hu : a ∈ Prod.fst '' closure (tail a T k) := by
      by_contra hh
      obtain ⟨n,⟨hl,hm⟩,_⟩ := ha _
        (isClosedMap_fst_of_compactSpace _ isClosed_closure).isOpen_compl hh k
        1 one_pos 1 one_pos (fun _ => 0)
      exact hm ⟨(a^n,step T n),subset_closure ⟨n,hl,rfl⟩,rfl⟩
    obtain ⟨⟨x,y⟩,h,rfl⟩ := hu
    exact ⟨y,h⟩
  have hs : Antitone D := fun _ _ h =>
    Set.preimage_mono (closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr h)))
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D
    (fun i j => ⟨max i j,hs (le_max_left _ _),hs (le_max_right _ _)⟩)
    hn (fun k => (hc k).isCompact) hc
  exact ⟨p,Set.mem_iInter.mpr fun i => Set.mem_iInter.mp hp i⟩

theorem diag (ha : Placed a) : (a,(1:E T)) ∈ links a T := by
  refine id_mem ((links_closed a T).preimage (continuous_const.prodMk continuous_id))
    (present a T ha) ?_
  intro p hp D hd' hs
  have hc := isClosedMap_fst_of_compactSpace _
    ((links_closed a T).inter (hd'.preimage continuous_snd))
  have h : a ∈ (Prod.fst '' (links a T ∩ Prod.snd ⁻¹' D))ᶜ := by
    rintro ⟨⟨x,y⟩,⟨hy,hz⟩,h⟩
    change x = a at h
    subst x
    exact Set.disjoint_left.mp hs hy hz
  intro k hk ε he α
  obtain ⟨n,⟨_,hm⟩,hn,hf⟩ := ha _ hc.isOpen_compl h 0 k hk ε he α
  exact ⟨n,fun hn' => hm ⟨(a^n,p^n),⟨link_pow a T hp n hn,hn'⟩,rfl⟩,hn,hf⟩

end Katznelson.Hull
end
