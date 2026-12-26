module

public import IET.ExtractionMeasurableSimple

/-! # First nonvanishing of an equivariant line on varying filtrations -/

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

variable {V : X → Submodule K M} {ℓ : X → M →ₗ[K] K} {c : X → K}
    {τ : Motion s M}

/-- A linear functional on a rational invariant numerator, expressed on
the ambient space and covariant on the numerator. -/
structure Line (μ : Measure X) (S : X → X) (J : Regular X K) (τ : Motion s M)
    (V : X → Submodule K M) (ℓ : X → M →ₗ[K] K) (c : X → K) : Prop where
  stable : Stable μ S (act τ) J.Good V
  reg : J.Hom ℓ
  nonzero : ∀ᵐ x ∂μ, ∃ f ∈ V x, ℓ x f ≠ 0
  multiplier : ∀ᵐ x ∂μ, c x ≠ 0
  moves : ∀ᵐ x ∂μ, ∀ f ∈ V x, ℓ (S x) (τ x f) = c x * s x (ℓ x f)

def Sees (μ : Measure X) (U : X → Submodule K M) (ℓ : X → M →ₗ[K] K) :=
  ∀ᵐ x ∂μ, ∃ f ∈ U x, ℓ x f ≠ 0

theorem switch (P : ℕ → Prop) (n : ℕ) (h : P 0) (hn : ¬ P n) :
    ∃ i < n, P i ∧ ¬ P (i+1) := by
  induction n with
  | zero => exact (hn h).elim
  | succ n ih =>
    by_cases hp : P n
    · exact ⟨n,by omega,hp,hn⟩
    obtain ⟨i,hi,hh⟩ := ih hp
    exact ⟨i,by omega,hh⟩

variable {U W : X → Submodule K M} [FiniteDimensional K M]

theorem stable_inf (hu : Stable μ S (act τ) J.Good U) (hw : Stable μ S (act τ) J.Good W) :
    Stable μ S (act τ) J.Good (fun x => U x ⊓ W x) := by
  refine ⟨hu.good.inf hw.good,?_⟩
  filter_upwards [hu.moves,hw.moves] with x hx hy
  rw [Submodule.coe_inf,Submodule.coe_inf,Set.image_inter (show Function.Injective (act τ x) from (τ x).injective),hx,hy]

omit [FiniteDimensional K M] in
theorem Line.restrict (h : Line μ S J τ V ℓ c) (hu : Stable μ S (act τ) J.Good U)
    (hle : U ≤ᵐ[μ] V) (hn : Sees μ U ℓ) : Line μ S J τ U ℓ c := by
  refine ⟨hu,h.reg,hn,h.multiplier,?_⟩
  filter_upwards [h.moves,hle] with x hx hy f hf
  exact hx f (hy hf)

theorem Line.misses [IsProbabilityMeasure μ] (h : Line μ S J τ V ℓ c) (hS : Ergodic S μ)
    (hu : Stable μ S (act τ) J.Good U) (hle : U ≤ᵐ[μ] V)
    (hn : ¬ Sees μ U ℓ) : ∀ᵐ x ∂μ, ∀ f ∈ U x, ℓ x f = 0 := by
  let E := {x | ∃ f ∈ U x, ℓ x f ≠ 0}
  have hm : MeasurableSet E := by
    have he : E = {x | U x ≤ LinearMap.ker (ℓ x)}ᶜ := by
      ext x
      change (∃ f ∈ U x, ℓ x f ≠ 0) ↔ ¬ U x ≤ LinearMap.ker (ℓ x)
      exact ⟨fun ⟨_,h₁,h₂⟩ h₃ => h₂ (h₃ h₁),
        fun h => by
          by_contra! hn
          exact h (fun v hv => hn v hv)⟩
    rw [he]
    exact (hu.good.le h.reg.ker).compl
  have he : E ≤ᵐ[μ] S ⁻¹' E := by
    filter_upwards [h.moves,h.multiplier,hu.moves,hle] with x hx hc hm' hle'
    rintro ⟨v,hv,hv'⟩
    refine ⟨τ x v,(image_mem (τ x).injective hm' v).mpr hv,?_⟩
    rw [hx _ (hle' hv)]
    exact mul_ne_zero hc ((map_ne_zero_iff _ (s x).injective).mpr hv')
  rcases hS.ae_empty_or_univ_of_ae_le_preimage hm.nullMeasurableSet he with ha | ha
  · filter_upwards [ha] with x hx f hf
    by_contra hne
    exact (show x ∈ E → False from fun h' => Eq.mp hx h') ⟨f,hf,hne⟩
  · exact (hn (ha.mono fun x hx => Eq.mpr hx (Set.mem_univ x))).elim

end IET.Extraction
end
