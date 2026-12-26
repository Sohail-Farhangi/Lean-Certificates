module

public import IET.ExtractionMeasurableAffine

/-! # Extraction of a rational twisted map by equivariant affine selection -/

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

/-- Interface to invariant splitting: it suffices to treat normalized
affine spaces in Hom between simple factors in standard coordinates. -/
def SectionRule (μ : Measure X) (S : X → X) (J : Regular X K) (s : X → K ≃+* K) :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
  ∀ (α : Motion s (Fin m → K)) (β : Motion s (Fin n → K)),
    Simple μ S (act α) J.Good → Simple μ S (act β) J.Good →
    ∀ (c : X → K), (∀ᵐ x ∂μ, c x ≠ 0) →
    ∀ (W : X → Submodule K ((Fin n → K) →ₗ[K] (Fin m → K))), J.Good W →
    ∀ (p : X → (Fin n → K) →ₗ[K] (Fin m → K)), J.Hom p →
    (∀ᵐ x ∂μ, ∀ (v w : (Fin n → K) →ₗ[K] (Fin m → K)),
      (∀ b, α x (v b) = c x • w (β x b)) →
        (v - p x ∈ W x ↔ w - p (S x) ∈ W (S x))) →
      ∃ P : X → (Fin n → K) →ₗ[K] (Fin m → K),
        J.Hom P ∧ Twisted μ S (act α) (act β) c P ∧ (∀ᵐ x ∂μ, P x - p x ∈ W x)

variable [FiniteDimensional K M] [IsProbabilityMeasure μ]
    {τ : Motion s M} {V : X → Submodule K M} {ℓ : X → M →ₗ[K] K} {c : X → K}
    {m n : ℕ} {α : Motion s (Fin m → K)} {β : Motion s (Fin n → K)}

omit [IsProbabilityMeasure μ] in
theorem Line.sectionMap (h : Line μ S J τ V ℓ c) (hS : MeasurePreserving S μ μ)
    (rule : SectionRule μ S J s) (hm : 0 < m) (hn : 0 < n)
    (ha : Simple μ S (act α) J.Good) (hb : Simple μ S (act β) J.Good)
    (π : X → M →ₗ[K] ((Fin n → K) →ₗ[K] (Fin m → K))) (hr : J.Hom π)
    (hd : ∀ᵐ x ∂μ, Detects (V x) (ℓ x) (π x))
    (hp : ∀ᵐ x ∂μ, ∀ f ∈ V x, ∀ b, α x (π x f b) = π (S x) (τ x f) (β x b)) :
    ∃ P : X → (Fin n → K) →ₗ[K] (Fin m → K),
      J.Hom P ∧ Twisted μ S (act α) (act β) c P ∧ ∀ᵐ x ∂μ, P x ≠ 0 := by
  obtain ⟨p,hp',hl⟩ := h.level hr
  let W (x : X) := Lower (V x) (ℓ x) (π x)
  have hw : J.Good W := (h.stable.good.inf h.reg.ker).map hr
  have he : ∀ᵐ x ∂μ, ∀ (v w : (Fin n → K) →ₗ[K] (Fin m → K)),
      (∀ b, α x (v b) = c x • w (β x b)) →
        (v - p x ∈ W x ↔ w - p (S x) ∈ W (S x)) := by
    filter_upwards [h.levels_move hp,hl,hS.quasiMeasurePreserving.ae hl] with x hx hu hv v w h'
    exact hu.translate.trans ((hx _ _ h').trans hv.translate.symm)
  obtain ⟨P,hP,ht,hh⟩ := rule m n hm hn α β ha hb c h.multiplier W hw p
    (Regular.of_vec hp') he
  refine ⟨P,hP,ht,?_⟩
  filter_upwards [hd,hh,hl] with x hx hy hz
  obtain ⟨u,hu,he₁,he₂⟩ := hz.translate.mp hy
  exact fun h' => one_ne_zero (he₁.symm.trans (hx.2 _ hu (he₂.trans h')))

variable [FiniteDimensional K A] [FiniteDimensional K B] [CharZero K]
    {a : Motion s A} {b : Motion s B}
    {H : X → Submodule K (B →ₗ[K] A)} {line₀ : X → (B →ₗ[K] A) →ₗ[K] K}

/-- An expanding line in the full Hom produces a nonzero rational map on
a pair of simple subquotients. The only abstract input is affine selection. -/
theorem Line.extract (h : Line μ S J (motion a b) H line₀ c)
    (hS : Ergodic S μ) (rule : SectionRule μ S J s) :
    ∃ (U V : X → Submodule K A) (W Z : X → Submodule K B)
      (m n : ℕ) (P : Axis μ S J a U V (Fin m → K))
      (Q : Axis μ S J b W Z (Fin n → K))
      (T : X → (Fin n → K) →ₗ[K] (Fin m → K)),
      Piece μ S (act a) J.Good U V ∧ Piece μ S (act b) J.Good W Z ∧
      J.Hom T ∧ Twisted μ S (act P.β) (act Q.β) c T ∧ (∀ᵐ x ∂μ, T x ≠ 0) := by
  obtain ⟨U,V,W,Z,hA,hB,h',h₀⟩ := h.pair hS
  obtain ⟨m,hm,⟨P⟩⟩ := simple_axis hS hA
  obtain ⟨n,hn,⟨Q⟩⟩ := simple_axis hS hB
  obtain ⟨hd,ht⟩ := h'.grade_data h₀ hS.toMeasurePreserving hB.hi P Q
  obtain ⟨T,hT⟩ := h'.sectionMap hS.toMeasurePreserving rule hm hn
    (P.simple hA) (Q.simple hB) (grade P Q) (sandwich_reg P.hD Q.hL) hd ht
  exact ⟨U,V,W,Z,m,n,P,Q,T,hA,hB,hT⟩

end IET.Extraction
end
