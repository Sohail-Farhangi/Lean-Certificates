module

public import IET.ExtractionModuloFactor

/-! # Transfer of a finite coefficient alphabet from a layer to a simple factor -/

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

open scoped Matrix
open IET.Coefficient

variable {G a : Type*} [AddCommGroup G] [Countable G] [Algebra (Laurent G) K]
    [IsFractionRing (Laurent G) K] [Fintype a]

local notation "φ₀" => algebraMap (Laurent G) K
local notation "𝓡" => rational X G K

/-- Ambient encoders and decoders, inverse on a layer modulo its bottom
subspace. Long matrices need only describe the induced action on this layer. -/
def Layer (μ : Measure X) (S : X → X) (G a : Type*) [AddCommGroup G] [Countable G]
    [Algebra (Laurent G) K] [IsFractionRing (Laurent G) K] [Fintype a]
    (s : X → K ≃+* K) (α : Motion s A) (C D : X → Submodule K A) : Prop :=
  ∃ (L : X → A →ₗ[K] (a → K)) (R : X → (a → K) →ₗ[K] A),
    (rational X G K).Hom L ∧ (rational X G K).Hom R ∧
    (∀ᵐ x ∂μ, ∀ v ∈ D x, R x (L x v) - v ∈ C x) ∧
    (∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → ∃ M : Matrix a a (Laurent G),
      (∀ i j z, (M i j).coeff z ∈ ({0,1} : Set ℂ)) ∧
      ∀ v ∈ D x, R (S^[n] x)
        (change S s x n ∘ (M.map (algebraMap (Laurent G) K) *ᵥ L x v)) -
          travel S (act α) x n v ∈ C (S^[n] x))

end IET.Extraction
end
