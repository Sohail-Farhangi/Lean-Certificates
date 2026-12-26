module

public import IET.ExtractionModuloComplete
public import IET.LocalLayer

/-! # Excluding an expanding line for the long clock products -/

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

variable {ι : Type*} [Fintype ι] {α β : Motion s (ι → K)}
  {H : X → Submodule K ((ι → K) →ₗ[K] (ι → K))}
  {ℓ : X → ((ι → K) →ₗ[K] (ι → K)) →ₗ[K] K} {c : X → K}

open IET.Slide IET.Vertex
variable [DecidableEq ι] [CharZero K] [IsProbabilityMeasure μ]

set_option maxHeartbeats 700000 in
theorem clock_obstruction
    (hS : Ergodic S μ) (rule : SectionRule μ S 𝓡 s)
    (h : Line μ S 𝓡 (motion α β) H ℓ c)
    (he : Escaping μ S φ₀ s c)
    (u v : X → List ι) (g : X → ι → G)
    (hm : ∀ U V q, MeasurableSet {x | u x = U ∧ v x = V ∧ g x = q})
    (ho : ∀ᵐ x ∂μ, OrderList (u x) ∧ OrderList (v x) ∧ ∃ i, g x i ≠ 0)
    (ht : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n →
      ∃ (w : ι → List ι) (m : Moves (u x) (v x) (u (S^[n] x)) (v (S^[n] x)) w),
        Compatible (change S s x n).symm (labels φ₀ (g (S^[n] x))) (labels φ₀ (next (g x) w)) ∧
        (∀ i j z, (Prefix.polynomial (g x) w i j).coeff z ∈ ({0,1} : Set ℂ)) ∧
        (∀ y, travel S (act α) x n y = change S s x n ∘ (Slide.B φ₀ (g x) w *ᵥ y)) ∧
        (∀ y, travel S (act β) x n y = change S s x n ∘ m.reverse φ₀ (g x) y)) :
    False := by
  apply obstructed hS rule h he
  · filter_upwards [ht] with x hx n hn
    obtain ⟨w,_,_,hM,hf,_⟩ := hx n hn
    exact ⟨Prefix.polynomial (g x) w,hM,hf⟩
  · apply reverse_layers (β := β) hS.toMeasurePreserving u v g hm ho
    filter_upwards [ht] with x hx n hn
    obtain ⟨w,m,hc,hM,_,hb⟩ := hx n hn
    exact ⟨w,m,hc,hM,hb⟩

end IET.Extraction
end
