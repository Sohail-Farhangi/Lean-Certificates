module

public import IET.ExtractionMeasurableGrade

/-! # Turning an equivariant linear quotient into a normalized affine family -/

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

variable {V : X → Submodule K M} {ℓ : X → M →ₗ[K] K} {τ : Motion s M} {c : X → K}
    {π : X → M →ₗ[K] A}

/-- The level-one image is an affine subspace of the graded piece. -/
def Level (V : Submodule K M) (ℓ : M →ₗ[K] K) (π : M →ₗ[K] A) (a : A) : Prop :=
  ∃ v ∈ V, ℓ v = 1 ∧ π v = a

theorem Level.translate {V : Submodule K M} {ℓ : M →ₗ[K] K} {π : M →ₗ[K] A}
    {a b : A} (hb : Level V ℓ π b) : a - b ∈ Lower V ℓ π ↔ Level V ℓ π a := by
  obtain ⟨u,hu,hu',rfl⟩ := hb
  constructor
  · rintro ⟨w,⟨hw,hw'⟩,he⟩
    refine ⟨w + u, V.add_mem hw hu, ?_,?_⟩
    · rw [map_add,LinearMap.mem_ker.mp hw',hu',zero_add]
    · rw [map_add,he,sub_add_cancel]
  · rintro ⟨v,hv,hv',rfl⟩
    exact ⟨v-u,⟨V.sub_mem hv hu,LinearMap.mem_ker.mpr (by rw [map_sub,hv',hu',sub_self])⟩,map_sub _ _ _⟩

theorem Line.level [FiniteDimensional K M]
    (h : Line μ S J τ V ℓ c) (hp : J.Hom π) :
    ∃ p : X → A, J.Vec p ∧ ∀ᵐ x ∂μ, Level (V x) (ℓ x) (π x) (p x) := by
  obtain ⟨q,hq,hq'⟩ := h.stable.good
  obtain ⟨g,hg,hg'⟩ := (h.reg.comp hq).solve
  refine ⟨_,hp.apply (hq.apply (hg 1)),?_⟩
  filter_upwards [h.nonzero] with x hx
  obtain ⟨v,hv,hn⟩ := hx
  let w := (ℓ x v)⁻¹ • v
  have hw : ℓ x (q x w) = 1 := by
    rw [(hq' x).map_id _ ((V x).smul_mem _ hv),map_smul,smul_eq_mul,inv_mul_cancel₀ hn]
  refine ⟨_,(hq' x).map_mem (g x 1),?_,rfl⟩
  have he := hg' x w
  simp only [LinearMap.comp_apply,hw] at he
  exact he

variable {α : Motion s A} {β : Motion s B}
    {π' : X → M →ₗ[K] (B →ₗ[K] A)}

theorem Line.levels_move (h : Line μ S J τ V ℓ c)
    (hp : ∀ᵐ x ∂μ, ∀ f ∈ V x, ∀ b, α x (π' x f b) = π' (S x) (τ x f) (β x b)) :
    ∀ᵐ x ∂μ, ∀ (v w : B →ₗ[K] A), (∀ b, α x (v b) = c x • w (β x b)) →
      (Level (V x) (ℓ x) (π' x) v ↔ Level (V (S x)) (ℓ (S x)) (π' (S x)) w) := by
  filter_upwards [h.stable.moves,h.multiplier,h.moves,hp] with x hx hc he hp v w hw
  constructor
  · rintro ⟨f,hf,h₁,rfl⟩
    refine ⟨(c x)⁻¹ • τ x f,(V (S x)).smul_mem _
      ((image_mem (τ x).injective hx _).mpr hf),?_,?_⟩
    · rw [map_smul,he _ hf,h₁,map_one,mul_one,smul_eq_mul,inv_mul_cancel₀ hc]
    · ext b
      obtain ⟨u,rfl⟩ := (β x).surjective b
      rw [map_smul,LinearMap.smul_apply,← hp _ hf,hw,inv_smul_smul₀ hc]
  · rintro ⟨g,hg,h₁,rfl⟩
    obtain ⟨f,hf⟩ := (τ x).surjective (c x • g)
    have hv := (image_mem (τ x).injective hx f).mp
      (by rw [hf]; exact (V (S x)).smul_mem _ hg)
    refine ⟨f,hv,?_,?_⟩
    · have ht := he _ hv
      rw [hf,map_smul,h₁,smul_eq_mul] at ht
      exact (s x).injective ((mul_left_cancel₀ hc ht.symm).trans (map_one _).symm)
    · ext b
      apply (α x).injective
      rw [hp _ hv,hf,map_smul,LinearMap.smul_apply,hw]

end IET.Extraction
end
