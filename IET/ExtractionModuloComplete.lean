module

public import IET.ExtractionModuloPresented

/-! # Contradiction for a twisted line with an escaping coefficient -/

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

theorem forward_layer
    (hf : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → ∃ M : Matrix ι ι (Laurent G),
      (∀ i j z, (M i j).coeff z ∈ ({0,1} : Set ℂ)) ∧ ∀ y,
        travel S (act α) x n y = change S s x n ∘ (M.map φ₀ *ᵥ y)) :
    Layer μ S G ι s α ⊥ ⊤ := by
  refine ⟨_,_,(𝓡).fixed LinearMap.id,(𝓡).fixed LinearMap.id,
    .of_forall (fun x v _ => ?_),?_⟩
  · exact (sub_self _)
  · filter_upwards [hf] with x hx n hn
    obtain ⟨M,hM,hm⟩ := hx n hn
    exact ⟨M,hM,fun v _ => (sub_eq_zero.mpr (hm v).symm)⟩

set_option maxHeartbeats 700000 in
/-- Transfer both finite alphabets to the simple subquotients detected
by the expanding line. Only one layer of the reverse action contributes. -/
theorem obstructed [CharZero K] [IsProbabilityMeasure μ]
    (hS : Ergodic S μ) (rule : SectionRule μ S 𝓡 s)
    (h : Line μ S 𝓡 (motion α β) H ℓ c)
    (he : Escaping μ S φ₀ s c)
    (hf : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → ∃ M : Matrix ι ι (Laurent G),
      (∀ i j z, (M i j).coeff z ∈ ({0,1} : Set ℂ)) ∧ ∀ y,
        travel S (act α) x n y = change S s x n ∘ (M.map φ₀ *ᵥ y))
    (hb : ∃ C D, Stable μ S (act β) (𝓡).Good C ∧ Stable μ S (act β) (𝓡).Good D ∧
      Layer μ S G (ι × Bool) s β ⊥ C ∧ Layer μ S G ι s β C D ∧ Layer μ S G Unit s β D ⊤) :
    False := by
  obtain ⟨U,V,W,Z,m,n,P,Q,T,hp,hq,hm,ht,hn⟩ := h.extract hS rule
  obtain ⟨C,D,hc,hd,h₀,h₁,h₂⟩ := hb
  have hs := hS.toMeasurePreserving
  have ha := (forward_layer hf).presented P hs hp (𝓡).bot (stable_top μ S 𝓡 α) P.bot P.top
  have hsm : ∀ᵐ x ∂μ, ∀ t : K, ∀ v : Fin m → K,
      act P.β x (t • v) = s x t • act P.β x v :=
    .of_forall fun x t v => (P.β x).map_smulₛₗ t v
  have hi : ∀ᵐ x ∂μ, Function.Injective (act P.β x) ∧ act P.β x 0 = 0 :=
    .of_forall fun x => ⟨(P.β x).injective,map_zero _⟩
  rcases Q.intersection hq hc with hl | hr
  · rcases Q.intersection hq hd with hl' | hr'
    · have hb := h₂.presented Q hs hq hd.good (stable_top μ S 𝓡 β) hl' Q.top
      exact no_twisted hs ha hb hsm hi he ht hm hn
    · have hb := h₁.presented Q hs hq hc.good hd hl hr'
      exact no_twisted hs ha hb hsm hi he ht hm hn
  · have hb := h₀.presented Q hs hq (𝓡).bot hc Q.bot hr
    exact no_twisted hs ha hb hsm hi he ht hm hn

end IET.Extraction
end
