module

public import IET.ExtractionSimple

/-! # Recovering a twisted map on a single Hom piece

The invariant-complement input is separate from the admissibility input.
In the rational-family application the latter is closure under the indicated
single-valued linear algebra constructions.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory

namespace IET.Extraction

variable {K X M A B : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [MeasurableSpace X] {μ : Measure X}
    {S : X → X} {T : X → M → M} {c : X → K}
    {W : X → Submodule K M} {ℓ : X → M →ₗ[K] K}
    {π : X → M →ₗ[K] (B →ₗ[K] A)} {L : X → Submodule K (B →ₗ[K] A)}
    {α : X → A → A} {β : X → B → B}

/-- Transport of the restricted numerator, of the chosen line frame, of
evaluation in the Hom piece, and of the complement. Only the value one
is used for the line frame, so field substitutions are allowed. -/
def Transport (μ : Measure X) (S : X → X) (T : X → M → M) (c : X → K)
    (W : X → Submodule K M) (ℓ : X → M →ₗ[K] K)
    (π : X → M →ₗ[K] (B →ₗ[K] A)) (L : X → Submodule K (B →ₗ[K] A))
    (α : X → A → A) (β : X → B → B) : Prop :=
  ∀ᵐ x ∂μ, ∀ v ∈ W x,
    T x v ∈ W (S x) ∧
    (ℓ x v = 1 → ℓ (S x) (T x v) = c x) ∧
    (∀ b, α x (π x v b) = π (S x) (T x v) (β x b)) ∧
    (π x v ∈ L x → π (S x) (T x v) ∈ L (S x))

/-- Transport the unique normalized representative, rescaling at the
target by the inverse multiplier. -/
theorem Transport.twisted (hS : MeasurePreserving S μ μ)
    (ht : Transport μ S T c W ℓ π L α β)
    (hc : ∀ᵐ x ∂μ, c x ≠ 0)
    (hs : ∀ᵐ x ∂μ, Splits (Lower (W x) (ℓ x) (π x)) ((W x).map (π x)) (L x))
    {P : X → B →ₗ[K] A} (hn : ∀ᵐ x ∂μ, Normal (W x) (ℓ x) (π x) (L x) (P x)) :
    Twisted μ S α β c P := by
  filter_upwards [ht, hc, hn, hS.quasiMeasurePreserving.ae (hs.and hn)]
    with x hx hcx hnx hsn
  obtain ⟨hl, v, hv, hunit, heq⟩ := hnx
  obtain ⟨hv', hunit', heval, hl'⟩ := hx v hv
  have hn' : Normal (W (S x)) (ℓ (S x)) (π (S x)) (L (S x))
      ((c x)⁻¹ • π (S x) (T x v)) := by
    refine ⟨(L (S x)).smul_mem _ (hl' (heq.symm ▸ hl)), (c x)⁻¹ • T x v,
      (W (S x)).smul_mem _ hv', ?_, map_smul _ _ _⟩
    rw [map_smul, hunit' hunit, smul_eq_mul, inv_mul_cancel₀ hcx]
  have hcanon := hn'.unique hsn.2 hsn.1
  intro b
  rw [← heq, heval, ← hcanon, LinearMap.smul_apply, smul_inv_smul₀ hcx]

/-- Admissibility is needed just for the kernel and range of the uniquely
specified normalized matrix. This field is not an assertion that all
pointwise choices are measurable. -/
def Admissible (μ : Measure X) (W : X → Submodule K M) (ℓ : X → M →ₗ[K] K)
    (π : X → M →ₗ[K] (B →ₗ[K] A)) (L : X → Submodule K (B →ₗ[K] A))
    (okA : (X → Submodule K A) → Prop) (okB : (X → Submodule K B) → Prop) : Prop :=
  ∀ P : X → B →ₗ[K] A, (∀ᵐ x ∂μ, Normal (W x) (ℓ x) (π x) (L x) (P x)) →
    okB (fun x => LinearMap.ker (P x)) ∧ okA (fun x => LinearMap.range (P x))

/-- Extraction from a single split Hom piece. The result retains the
normalizing equation, to identify the constructed map as a rational family
when admissibility of rational constructions is available. -/
theorem extract_piece [NeZero μ] (hS : MeasurePreserving S μ μ) (hc : ∀ᵐ x ∂μ, c x ≠ 0)
    (hd : ∀ᵐ x ∂μ, Detects (W x) (ℓ x) (π x))
    (hs : ∀ᵐ x ∂μ, Splits (Lower (W x) (ℓ x) (π x)) ((W x).map (π x)) (L x))
    (ht : Transport μ S T c W ℓ π L α β)
    {okA : (X → Submodule K A) → Prop} {okB : (X → Submodule K B) → Prop}
    (hsA : Simple μ S α okA) (hsB : Simple μ S β okB)
    (hα : ∀ᵐ x ∂μ, Function.Injective (α x) ∧ α x 0 = 0)
    (hβ : ∀ᵐ x ∂μ, Function.Surjective (β x))
    (ha : Admissible μ W ℓ π L okA okB) :
    ∃ P : X → B →ₗ[K] A, Twisted μ S α β c P ∧
      (∀ᵐ x ∂μ, Function.Bijective (P x)) ∧
      (∀ᵐ x ∂μ, Normal (W x) (ℓ x) (π x) (L x) (P x)) := by
  classical
  let P (x : X) := if h : ∃ z, Normal (W x) (ℓ x) (π x) (L x) z then h.choose else 0
  have hn : ∀ᵐ x ∂μ, Normal (W x) (ℓ x) (π x) (L x) (P x) := by
    filter_upwards [hd, hs] with x hx hy
    have hex := hx.exists_normal hy
    unfold P
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have htw := ht.twisted hS hc hs hn
  refine ⟨P, htw, htw.bijective hsA hsB hα hβ hc (ha P hn) ?_, hn⟩
  filter_upwards [hn, hd] with x hx hy
  exact hx.ne_zero hy

end IET.Extraction
end
