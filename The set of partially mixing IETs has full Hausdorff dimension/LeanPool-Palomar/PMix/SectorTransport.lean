module

public import PMix.SectorCluster
public import Mathlib.Data.Set.Card

/-! # Transport of a localized permutation to a new chart -/
@[expose] public section
namespace PMix.Sectors
open Set
variable {X Γ : Type*} {A : Set (Set X)} {x y z : X}
    {g : Γ → X → X} {e : Equiv.Perm X} {U : Set X} {d : ℕ}

structure Acts (g : Γ → X → X) (e : Equiv.Perm X) : Prop where
  fwd : ∀ a b, PairLink g a b (e a) (e b)
  rev : ∀ a b, PairLink g a b (e.symm a) (e.symm b)

theorem Acts.symm (he : Acts g e) : Acts g e.symm := ⟨he.rev,he.fwd⟩

theorem Acts.trans {f : Equiv.Perm X} (he : Acts g e) (hf : Acts g f) (hm : Moves g) :
    Acts g (e.trans f) :=
  ⟨fun _ _ ↦ (he.fwd _ _).trans hm (hf.fwd _ _),fun _ _ ↦ (hf.rev _ _).trans hm (he.rev _ _)⟩

theorem Localized.transport (h : Localized g U) (hm : Moves g) (he : Acts g e) :
    Localized g (e '' U) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨f,hf,hg,hi,hfix,hact⟩ := h x hx y hy
  refine ⟨fun a ↦ e (f (e.symm a)),by simp [hf],?_,?_,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    simp only [Equiv.symm_apply_apply]
    exact mem_image_of_mem e (hg ha)
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hab
    simp only [Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] at hab
    exact congrArg e (hi ha hb hab)
  · intro a ha
    simp only [hfix (e.symm a) (fun hh ↦ ha ⟨_,hh,e.apply_symm_apply a⟩),Equiv.apply_symm_apply]
  · intro a b
    have hh := hact (e.symm a) (e.symm b)
    refine ⟨((he.rev a b).trans hm hh.1).trans hm (he.fwd _ _),?_⟩
    have hb := ((he.rev (e (f (e.symm a))) (e (f (e.symm b)))))
    simp only [Equiv.symm_apply_apply] at hb
    simpa only [Equiv.apply_symm_apply] using (hb.trans hm hh.2).trans hm (he.fwd _ _)

def patches (g : Γ → X → X) (d : ℕ) : Set (Set X) :=
  {U | Localized g U ∧ U.Finite ∧ U.ncard = d}

theorem Acts.patch (he : Acts g e) (hm : Moves g) (hu : U ∈ patches g d) :
    e '' U ∈ patches g d :=
  ⟨hu.1.transport hm he,hu.2.1.image e,(ncard_image_of_injective U e.injective).trans hu.2.2⟩

theorem Acts.push (he : Acts g e) (hm : Moves g) (h : y ∈ cluster (patches g d) x) :
    e y ∈ cluster (patches g d) (e x) := by
  intro S hs hx
  apply h (e ⁻¹' S) _ hx
  rintro T hT ⟨a,ha,ha'⟩ b hb
  exact hs _ (he.patch hm hT) ⟨e a,ha,mem_image_of_mem _ ha'⟩ (mem_image_of_mem _ hb)

end PMix.Sectors
