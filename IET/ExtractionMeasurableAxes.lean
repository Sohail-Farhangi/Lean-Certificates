module

public import IET.ExtractionMeasurableConjugate

/-! # Naturality of the block stabilizer under two moving frames -/

@[expose] public section
noncomputable section
namespace IET.Split

open Filter MeasureTheory Module IET.Extraction

variable {X K A B M : Type*} [MeasurableSpace X] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M]
    {μ : Measure X} {S : X → X} {J : Regular X K}
    {s : X → K ≃+* K} {σ : K ≃+* K}

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable (α : A ≃ₛₗ[(σ : K →+* K)] A) (β : B ≃ₛₗ[(σ : K →+* K)] B)
    {U V : Submodule K (B →ₗ[K] A)} {p q : B →ₗ[K] A}

def axes : (A × B) ≃ₛₗ[(σ : K →+* K)] (A × B) where
  toFun z := (α z.1, β z.2)
  invFun z := (α.symm z.1, β.symm z.2)
  left_inv _ := Prod.ext (α.symm_apply_apply _) (β.symm_apply_apply _)
  right_inv _ := Prod.ext (α.apply_symm_apply _) (β.apply_symm_apply _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' t z := Prod.ext (α.map_smulₛₗ t z.1) (β.map_smulₛₗ t z.2)

theorem move_axes (a : End K A) (b : End K B) :
    move (axes α β) (axes α β) (a.prodMap b) =
      (move α α a).prodMap (move β β b) := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨v,w⟩,rfl⟩ := (axes α β).surjective z
  rw [move_apply]
  change (α (a v),β (b w)) = (move α α a (α v), move β β b (β w))
  rw [move_apply,move_apply]

theorem move_action (a : End K A) (b : End K B) (f : B →ₗ[K] A) :
    move α β (a.comp f - f.comp b) =
      (move α α a).comp (move α β f) - (move α β f).comp (move β β b) := by
  ext w
  obtain ⟨v,rfl⟩ := β.surjective w
  rw [move_apply,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    move_apply,move_apply,move_apply,move_apply,map_sub]

def acts (U : Submodule K (B →ₗ[K] A)) (p : B →ₗ[K] A) (a : End K A) (b : End K B) :=
  ∀ f : B →ₗ[K] A, f - p ∈ U → a.comp f - f.comp b ∈ U

theorem block_iff (d : End K (A × B)) :
    d ∈ Block U p ↔ ∃ (a : End K A) (b : End K B), d = a.prodMap b ∧ acts U p a b := by
  constructor
  · rintro ⟨a,b,rfl,h,hp⟩
    refine ⟨a,b,rfl,fun f hf => ?_⟩
    have he := h _ hf
    rw [LinearMap.comp_sub,LinearMap.sub_comp,sub_sub_sub_comm] at he
    simpa using U.add_mem he hp
  · rintro ⟨a,b,rfl,h⟩
    have hp := h p (by simp)
    refine ⟨a,b,rfl,fun f hf => ?_,hp⟩
    have he := h (f+p) (by simpa using hf)
    rw [LinearMap.comp_add,LinearMap.add_comp,add_sub_add_comm] at he
    simpa using U.sub_mem he hp

theorem conjugate_block
    (h : ∀ f, f - p ∈ U ↔ move α β f - q ∈ V) (d : End K (A × B)) :
    move (axes α β) (axes α β) d ∈ Block V q ↔ d ∈ Block U p := by
  have hp := (h p).mp (by simp)
  have hv (w) : w ∈ U ↔ move α β w ∈ V := by
    constructor
    · intro hw
      have he := (h (w + p)).mp (by simpa using hw)
      rw [map_add,add_sub_assoc] at he
      simpa using V.sub_mem he hp
    · intro hw
      have he := V.add_mem hw hp
      rw [← add_sub_assoc,← map_add] at he
      simpa using (h _).mpr he
  have ha (a : End K A) (b : End K B) :
      acts V q (move α α a) (move β β b) ↔ acts U p a b := by
    constructor
    · intro h' w hw
      rw [hv,move_action]
      exact h' _ ((h _).mp hw)
    · intro h' w hw
      obtain ⟨f,rfl⟩ := (move α β).surjective w
      rw [← move_action,← hv]
      exact h' _ ((h _).mpr hw)
  rw [block_iff,block_iff]
  constructor
  · rintro ⟨a,b,he,hh⟩
    obtain ⟨a,rfl⟩ := (move α α).surjective a
    obtain ⟨b,rfl⟩ := (move β β).surjective b
    rw [← move_axes] at he
    exact ⟨a,b,(move (axes α β) (axes α β)).injective he,(ha _ _).mp hh⟩
  · rintro ⟨a,b,rfl,hh⟩
    exact ⟨_,_,move_axes α β a b,(ha a b).mpr hh⟩

end IET.Split
end
