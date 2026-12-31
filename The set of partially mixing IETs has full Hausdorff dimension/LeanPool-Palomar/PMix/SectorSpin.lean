module

public import PMix.SectorTransport

/-! # Localizing a cyclic permutation by shrinking its support -/
@[expose] public section
namespace PMix.Sectors
open Set
variable {X Γ : Type*} {A : Set (Set X)} {x y z : X}
    {g : Γ → X → X} {e : Equiv.Perm X} {U : Set X} {d : ℕ}


structure Spin (g : Γ → X → X) (U : Set X) (f : X → X) : Prop where
  into : MapsTo f U U
  inj : InjOn f U
  fix : ∀ a, a ∉ U → f a = a
  approx : ∀ a b, ∃ e : Equiv.Perm X, Acts g e ∧ e a = f a ∧ e b = f b

variable {f : X → X}

theorem Spin.link (h : Spin g U f) (a b : X) :
    PairLink g a b (f a) (f b) ∧ PairLink g (f a) (f b) a b := by
  obtain ⟨e,he,ha,hb⟩ := h.approx a b
  rw [← ha,← hb]
  exact ⟨he.fwd _ _,by simpa using he.rev (e a) (e b)⟩

theorem Spin.comp {k : X → X} (h : Spin g U f) (hk : Spin g U k) (hm : Moves g) :
    Spin g U (k ∘ f) := by
  refine ⟨hk.into.comp h.into,hk.inj.comp h.inj h.into,?_,?_⟩
  · intro a ha
    rw [Function.comp_apply,h.fix a ha,hk.fix a ha]
  intro a b
  obtain ⟨e,he,ha,hb⟩ := h.approx a b
  obtain ⟨t,ht,ha',hb'⟩ := hk.approx (f a) (f b)
  exact ⟨_,he.trans ht hm,by simp [ha,ha'],by simp [hb,hb']⟩

theorem Spin.unit (hm : Moves g) (U : Set X) : Spin g U id := by
  obtain ⟨i,hi⟩ := hm.id
  exact ⟨mapsTo_id _,injOn_id _,fun _ _ ↦ rfl,fun _ _ ↦
    ⟨Equiv.refl X,⟨fun _ _ ↦ ⟨i,hi _,hi _⟩,fun _ _ ↦ ⟨i,hi _,hi _⟩⟩,rfl,rfl⟩⟩

def Cyclic (U : Set X) (f : X → X) :=
  ∀ S : Set X, S ⊆ U → S.Nonempty → MapsTo f S S → U ⊆ S

theorem Spin.localize (h : Spin g U f) (hm : Moves g) (hc : Cyclic U f) :
    Localized g U := by
  intro a ha b hb
  let S := {x | ∃ k : X → X, Spin g U k ∧ k a = x}
  have hs : S ⊆ U := by
    rintro _ ⟨k,hk,rfl⟩
    exact hk.into ha
  have he : S.Nonempty := ⟨a,id,Spin.unit hm U,rfl⟩
  have hf : MapsTo f S S := by
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨_,hk.comp h hm,rfl⟩
  obtain ⟨k,hk,hb'⟩ := hc _ hs he hf hb
  exact ⟨k,hb',hk.into,hk.inj,hk.fix,hk.link⟩

end PMix.Sectors
