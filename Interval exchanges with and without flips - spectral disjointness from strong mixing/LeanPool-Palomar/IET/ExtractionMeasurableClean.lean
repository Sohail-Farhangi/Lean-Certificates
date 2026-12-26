module

public import IET.ExtractionMeasurableKilled

/-! # The infinitesimal stabilizer passes the trace test almost everywhere -/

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

variable [FiniteDimensional K A] [FiniteDimensional K B] [CharZero K]
    [Nontrivial A] [Nontrivial B] [IsProbabilityMeasure μ]

theorem clean_block (J : Regular X K) (s : X → K ≃+* K) (α : Motion s A) (β : Motion s B)
    (ha : Simple μ S (act α) J.Good) (hb : Simple μ S (act β) J.Good)
    (c : X → K) (hc : ∀ᵐ x ∂μ, c x ≠ 0)
    (W : X → Submodule K (B →ₗ[K] A)) (hw : J.Good W)
    (p : X → B →ₗ[K] A) (hp : J.Hom p)
    (ht : ∀ᵐ x ∂μ, ∀ v w : B →ₗ[K] A, (∀ b, α x (v b) = c x • w (β x b)) →
      (v - p x ∈ W x ↔ w - p (S x) ∈ W (S x))) :
    ∀ᵐ x ∂μ, Clean (Algebra.adjoin K (Block (W x) (p x) : Set (End K (A × B)))) := by
  let R (x) := Algebra.adjoin K (Block (W x) (p x) : Set (End K (A × B)))
  have hr : J.Good (fun x => (R x).toSubmodule) := (block_good hw hp).adjoin
  let i := LinearMap.inl K A B
  let j := LinearMap.inr K A B
  have hi (x) : ∀ d ∈ R x, ∀ z ∈ LinearMap.range i, d z ∈ LinearMap.range i := by
    apply envelope_preserves
    rintro _ ⟨a,b,rfl,_,_⟩ _ ⟨v,rfl⟩
    exact ⟨a v,Prod.ext rfl (map_zero b).symm⟩
  have hj (x) : ∀ d ∈ R x, ∀ z ∈ LinearMap.range j, d z ∈ LinearMap.range j := by
    apply envelope_preserves
    rintro _ ⟨a,b,rfl,_,_⟩ _ ⟨v,rfl⟩
    exact ⟨b v,Prod.ext (map_zero a).symm rfl⟩
  have hh : ∀ᵐ x ∂μ, ∃ T : (A × B) ≃ₛₗ[(s x : K →+* K)] (A × B),
      (∀ v, T (i v) = i (α x v)) ∧ (∀ w, T (j w) = c x • j (β x w)) ∧
      (∀ d, move T T d ∈ R (S x) ↔ d ∈ R x) := by
    filter_upwards [ht,hc] with x hx hn
    let e := scaled (β x) (c x) hn
    refine ⟨axes (α x) e,fun v => Prod.ext rfl (map_zero e),?_,?_⟩
    · exact fun _ => Prod.ext ((map_zero (α x)).trans (smul_zero _).symm) rfl
    · apply move_envelope
      apply conjugate_block
      intro f
      apply hx
      intro b
      rw [← move_apply (α x) e f b]
      change move (α x) e f (c x • β x b) = _
      rw [map_smul]
  have h₁ := kills_all ha hr i (by intro x y h; exact congrArg Prod.fst h) hi (by
    filter_upwards [hh] with x hx
    obtain ⟨T,he,_,hm⟩ := hx
    exact ⟨T,1,one_ne_zero, fun v => by rw [he,one_smul],hm⟩)
  have h₂ := kills_all hb hr j (by intro x y h; exact congrArg Prod.snd h) hj (by
    filter_upwards [hh,hc] with x hx hn
    obtain ⟨T,_,he,hm⟩ := hx
    exact ⟨T,c x,hn,he,hm⟩)
  filter_upwards [h₁,h₂] with x h₁ h₂ d hd he
  have hz : d ∈ traceRadical (R x) := ⟨hd,he⟩
  apply LinearMap.ext
  intro z
  have hv : z = i z.1 + j z.2 := by ext <;> simp [i,j]
  rw [hv,map_add,h₁ _ _ hz,h₂ _ _ hz,add_zero]
  rfl

end IET.Split
end
