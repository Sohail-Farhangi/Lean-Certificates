module

public import PMix.SectorFlat

/-! # Extending pair equalities along a connected family of patches -/
@[expose] public section
namespace PMix.Sectors
open Set

variable {X Y : Type*} {U V O S : Set X} {patches : Set (Set X)} {B : X → X → Y}
    {z w : X} {c : Y}

/-- A union of patches that cannot be split into two parts by assigning
each patch to just one part. -/
structure Region (patches : Set (Set X)) (O : Set X) : Prop where
  inside : ∀ T ∈ patches, T ⊆ O
  connected : ∀ S : Set X, (S ∩ O).Nonempty →
    (∀ T ∈ patches, (S ∩ T).Nonempty → T ⊆ S) → O ⊆ S

structure Seed (patches : Set (Set X)) (U V : Set X) (z w : X) : Prop where
  left : U ∈ patches
  right : V ∈ patches
  first : z ∈ U
  second : z ∈ V
  only : ∀ x ∈ U, x ∈ V → x = z
  extra : w ∈ V
  fresh : w ∉ U
  size : ∀ T ∈ patches, ¬ U ∪ V ⊆ T

variable (R : Region patches O) (sym : ∀ T ∈ patches, TransitiveOn B T)

include R sym in
theorem enlarge (hs : (S ∩ O).Nonempty) (ht : TransitiveOn B S) (hf : Flat B S c)
    (hu : ∀ T ∈ patches, ¬ S ⊆ T) {x : X} (hx : x ∈ O) :
    ∃ W : Set X, S ⊆ W ∧ x ∈ W ∧ TransitiveOn B W ∧ Flat B W c := by
  let D := {x | ∃ W : Set X, S ⊆ W ∧ x ∈ W ∧ TransitiveOn B W ∧ Flat B W c}
  obtain ⟨v,hv,hv'⟩ := hs
  refine R.connected D ⟨v,⟨S,Subset.rfl,hv,ht,hf⟩,hv'⟩ ?_ hx
  rintro T hT ⟨u,⟨W,hw,hu',hw',hF⟩,ht'⟩ y hy
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp (hu T hT)
  refine ⟨W ∪ T,hw.trans subset_union_left,.inr hy,hw'.join (sym T hT) hu' ht',?_⟩
  exact hF.join hw' (sym T hT) hu' ht' (hw ha) ha'

theorem Seed.start (h : Seed patches U V z w) (ht : ∀ T ∈ patches, TransitiveOn B T) :
    TransitiveOn B (U ∪ V) ∧ Flat B (U ∪ V) (B z w) := by
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp (show ¬ U ⊆ V from fun hh ↦ h.size _ h.right
    (union_subset hh Subset.rfl))
  have h₀ := ht U h.left
  have h₁ := ht V h.right

  have hf : Flat B U (B z w) := fun _ hi _ hj hn ↦
    off_diagonal h₀ h₁ h.first h.second h.only h.extra h.fresh hi hj hn
  exact ⟨h₀.join h₁ h.first h.second,hf.join h₀ h₁ h.first h.second ha ha'⟩

include R sym in
theorem Region.flat (h : Seed patches U V z w) : Flat B O (B z w) := by
  intro i hi j hj hn
  have h₀ := h.start sym
  have hz : z ∈ O := R.inside U h.left h.first
  obtain ⟨W,hW,hi,ht,hf⟩ := enlarge (S:=U ∪ V) R sym
    ⟨z,.inl h.first,hz⟩ h₀.1 h₀.2 h.size hi
  obtain ⟨Y,hY,hj,_,hg⟩ := enlarge R sym ⟨z,hW (.inl h.first),hz⟩ ht hf
    (fun T hT h' ↦ h.size T hT (hW.trans h')) hj
  exact hg i (hY hi) j hj hn


include R sym in
theorem Region.outside {x y : X} (hx : x ∉ O) (hy : y ∈ O) :
    ∀ w ∈ O, B x w = B x y := by
  change O ⊆ {w | B x w = B x y}
  refine R.connected _ ⟨y,rfl,hy⟩ ?_
  rintro T hT ⟨a,ha,ha'⟩ w hw
  obtain ⟨g,hg,_,_,hfix,he⟩ := sym T hT a ha' w hw
  have hh := he x a
  rw [hg,hfix x (fun h ↦ hx (R.inside T hT h))] at hh
  exact hh.trans ha

end PMix.Sectors
