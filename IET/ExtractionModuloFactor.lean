module

public import IET.ExtractionMeasurableRule
public import IET.ExtractionModuloObstruction

/-! # Locating a simple subquotient on a prescribed filtration -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Flags

variable {X K A B M : Type*} [MeasurableSpace X] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M]
    {μ : Measure X} {S : X → X} {J : Regular X K}
    {s : X → K ≃+* K} {σ : K ≃+* K}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable [FiniteDimensional K A] [FiniteDimensional K B]
  {α : Motion s A} {U V W Z : X → Submodule K A}

theorem Axis.intersection (P : Axis μ S J α U V B)
    (hp : Piece μ S (act α) J.Good U V) (hw : Stable μ S (act α) J.Good W) :
    (∀ᵐ x ∂μ, ∀ v ∈ V x ⊓ W x, P.D x v = 0) ∨
    (∀ᵐ x ∂μ, ∀ b, ∃ v ∈ V x ⊓ W x, P.D x v = b) := by
  let F (x) := V x ⊓ W x
  have hf : Stable μ S (act α) J.Good F := stable_inf hp.hi hw
  let G (x) := (F x).map (P.D x)
  have hg : J.Good G := hf.good.map P.hD
  have hm : ∀ᵐ x ∂μ, act P.β x '' (G x : Set B) = (G (S x) : Set B) := by
    filter_upwards [hf.moves,P.carries] with x hx hc
    ext b
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨α x v,(image_mem (α x).injective hx v).mpr hv,hc v hv.1⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨u,hu,rfl⟩ : v ∈ α x '' (F x : Set A) := hx.symm ▸ hv
      exact ⟨P.D x u,⟨u,hu,rfl⟩,(hc u hu.1).symm⟩
  rcases P.simple hp G hg hm with h | h
  · left
    filter_upwards [h] with x hx v hv
    have hv' : P.D x v ∈ G x := ⟨v,hv,rfl⟩
    rw [hx] at hv'
    exact hv'
  · right
    filter_upwards [h] with x hx b
    exact (show b ∈ G x from by rw [hx]; trivial)

/-- The lift can be required to land in a smaller regular subspace when
that subspace still surjects. -/
theorem Regular.Good.sectionMap (hw : J.Good W) {D : X → A →ₗ[K] B} (hd : J.Hom D)
    (he : ∀ᵐ x ∂μ, ∀ b, ∃ v ∈ W x, D x v = b) :
    ∃ L : X → B →ₗ[K] A, J.Hom L ∧ ∀ᵐ x ∂μ, ∀ b, L x b ∈ W x ∧ D x (L x b) = b := by
  obtain ⟨p,hp,h⟩ := hw
  obtain ⟨g,hg,hg'⟩ := (hd.comp hp).solve
  refine ⟨_,hp.comp hg,?_⟩
  filter_upwards [he] with x hx b
  obtain ⟨v,hv,rfl⟩ := hx b
  have hh := hg' x v
  simp only [LinearMap.comp_apply,(h x).map_id _ hv] at hh
  exact ⟨(h x).map_mem _,hh⟩

omit [FiniteDimensional K B] in
/-- Change the extension off W to annihilate the entire lower layer. -/
theorem Regular.Good.testMap (hw : J.Good W) (hz : J.Good Z)
    {D : X → A →ₗ[K] B} (hd : J.Hom D)
    (he : ∀ᵐ x ∂μ, ∀ v ∈ W x ⊓ Z x, D x v = 0) :
    ∃ E : X → A →ₗ[K] B, J.Hom E ∧
      ∀ᵐ x ∂μ, ∀ v ∈ W x, ∀ w, w - v ∈ Z x → E x w = D x v := by
  obtain ⟨q,hq,h⟩ := hw
  obtain ⟨p,hp,h'⟩ := hz
  let r x := LinearMap.id - p x
  have hr : J.Hom r := (J.fixed LinearMap.id).sub hp
  obtain ⟨g,hg,hg'⟩ := (hr.comp hq).solve
  refine ⟨_,hd.comp (hq.comp (hg.comp hr)),?_⟩
  filter_upwards [he] with x hx v hv w hw'
  have hker (u) : r x u = 0 ↔ u ∈ Z x := by
    change u - p x u = 0 ↔ _
    rw [sub_eq_zero,(h' x).mem_iff_map_id]
    exact eq_comm
  have heq := (hker _).mpr hw'
  rw [map_sub,sub_eq_zero] at heq
  have hh := hg' x v
  simp only [LinearMap.comp_apply,(h x).map_id _ hv] at hh
  change D x (q x (g x (r x w))) = D x v
  rw [heq, ← sub_eq_zero, ← map_sub]
  apply hx
  exact ⟨(W x).sub_mem ((h x).map_mem _) hv,(hker _).mp (by rw [map_sub,hh,sub_self])⟩

end IET.Extraction
end
