module

public import PMix.SectorTransport

/-! # A single intersection witnesses the mobile orbit -/
@[expose] public section
namespace PMix.Sectors
open Set
variable {X Γ : Type*} {A : Set (Set X)} {x y z : X}
    {g : Γ → X → X} {e : Equiv.Perm X} {U : Set X} {d : ℕ}

variable {V : Set X} {w : X}

structure Crossing (g : Γ → X → X) (d : ℕ) (z : X) : Prop where
  witness : ∃ U V w, U ∈ patches g d ∧ V ∈ patches g d ∧ z ∈ U ∧ z ∈ V ∧
    (∀ a ∈ U, a ∈ V → a = z) ∧ w ∈ V ∧ w ∉ U

theorem Crossing.region (c : Crossing g d z) (hz : z ∈ cluster (patches g d) y)
    (ho : (cluster (patches g d) y).Infinite) : HasRegion g y := by
  obtain ⟨U,V,w,hU,hV,hu,hv,hi,hw,h'⟩ := c.witness
  refine ⟨_,_,U,V,z,w,component (patches g d) y,
    ⟨⟨hU,z,hz,hu⟩,⟨hV,z,hz,hv⟩,hu,hv,hi,hw,h',?_⟩,fun _ ht ↦ ht.1.1,ho,root_mem _ _⟩
  intro T hT ht
  have h : U = T := eq_of_subset_of_ncard_le (subset_union_left.trans ht)
    (le_of_eq (hT.1.2.2.trans hU.2.2.symm)) hT.1.2.1
  exact h' (h.symm ▸ ht (.inr hw))

theorem Acts.crossing (h : Acts g e) (hm : Moves g) (c : Crossing g d z) :
    Crossing g d (e z) := by
  obtain ⟨U,V,w,hU,hV,hu,hv,hi,hw,h'⟩ := c.witness
  refine ⟨_,_,e w,h.patch hm hU,h.patch hm hV,mem_image_of_mem _ hu,mem_image_of_mem _ hv,
    ?_,mem_image_of_mem _ hw,?_⟩
  · rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hba⟩
    have hb' : a ∈ V := e.injective hba ▸ hb
    exact congrArg e (hi a ha hb')
  · rintro ⟨a,ha,h⟩
    exact h' (e.injective h ▸ ha)

theorem Acts.at_root (h : Acts g e) (hm : Moves g) (c : Crossing g d (e z))
    (ho : (cluster (patches g d) z).Infinite) : HasRegion g z := by
  have h' := h.symm.crossing hm c
  rw [Equiv.symm_apply_apply] at h'
  exact h'.region (root_mem _ _) ho

end PMix.Sectors
