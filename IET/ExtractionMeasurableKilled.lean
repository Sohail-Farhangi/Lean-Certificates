module

public import IET.ExtractionMeasurableAxes

/-! # The common kernel fills each simple summand -/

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

variable [FiniteDimensional K A] [FiniteDimensional K M]
    [CharZero K] [Nontrivial A] [IsProbabilityMeasure μ]
    {R : X → Subalgebra K (End K M)} {α : Motion s A}

theorem kills_all (h : Simple μ S (act α) J.Good)
    (hr : J.Good (fun x => (R x).toSubmodule))
    (e : A →ₗ[K] M) (hi : Function.Injective e)
    (hp : ∀ x, ∀ d ∈ R x, ∀ z ∈ LinearMap.range e, d z ∈ LinearMap.range e)
    (hm : ∀ᵐ x ∂μ, ∃ (T : M ≃ₛₗ[(s x : K →+* K)] M) (c : K), c ≠ 0 ∧
      (∀ v, T (e v) = c • e (α x v)) ∧ (∀ d, move T T d ∈ R (S x) ↔ d ∈ R x)) :
    ∀ᵐ x ∂μ, ∀ v, ∀ d ∈ traceRadical (R x), d (e v) = 0 := by
  let W x := killed e (traceRadical (R x))
  have hw : J.Good W := killed_good e (radical_good hr)
  have hs : ∀ᵐ x ∂μ, act α x '' (W x : Set A) = (W (S x) : Set A) := by
    filter_upwards [hm] with x hx
    obtain ⟨T,c,hc,he,ht⟩ := hx
    have hm' (d : End K M) (v : A) :
        move T T d (e (α x v)) = 0 ↔ d (e v) = 0 := by
      have h' := move_apply T T d (e v)
      rw [he,map_smul] at h'
      rw [← (show T (d (e v)) = 0 ↔ d (e v) = 0 from map_eq_zero_iff T T.injective),
        ← h',smul_eq_zero]
      exact (or_iff_right hc).symm
    ext v
    obtain ⟨z,rfl⟩ := (α x).surjective v
    change α x z ∈ α x '' (W x : Set A) ↔ _
    rw [mem_image (α x).injective]
    constructor
    · intro hz d hd
      obtain ⟨b,rfl⟩ := (move T T).surjective d
      exact (hm' b z).mpr (hz b ((move_radical T ht _).mp hd))
    · intro hz d hd
      exact (hm' d z).mp (hz _ ((move_radical T ht _).mpr hd))
  rcases h W hw hs with hh | hh
  · obtain ⟨x,hx⟩ := hh.exists
    have hne : LinearMap.range e ≠ ⊥ := by
      obtain ⟨a,ha⟩ := exists_ne (0 : A)
      intro h₀
      exact ha (hi (by rw [LinearMap.range_eq_bot.mp h₀]; rfl))
    obtain ⟨_,⟨v,rfl⟩,hne,hv⟩ := traceRadical_common_kernel (R x) _ hne (hp x)
    have hv' : v ∈ W x := hv
    rw [hx] at hv'
    exact (hne (by rw [show v = 0 from hv',map_zero])).elim
  · filter_upwards [hh] with x hx v
    exact (show v ∈ W x from by rw [hx]; trivial)

omit [FiniteDimensional K A] [Nontrivial A] [FiniteDimensional K M] [CharZero K] in
theorem envelope_preserves (L : Set (End K M)) (U : Submodule K M)
    (h : ∀ d ∈ L, ∀ v ∈ U, d v ∈ U) :
    ∀ d ∈ Algebra.adjoin K L, ∀ v ∈ U, d v ∈ U := by
  intro d hd
  induction hd using Algebra.adjoin_induction with
  | mem d hd => exact h d hd
  | algebraMap r => exact fun v hv => U.smul_mem r hv
  | add a b _ _ ha hb => exact fun v hv => U.add_mem (ha v hv) (hb v hv)
  | mul a b _ _ ha hb => exact fun v hv => ha _ (hb v hv)

def scaled (β : B ≃ₛₗ[(σ : K →+* K)] B) (c : K) (hc : c ≠ 0) :
    B ≃ₛₗ[(σ : K →+* K)] B where
  toFun v := c • β v
  invFun v := β.symm (c⁻¹ • v)
  left_inv _ := by simp only [inv_smul_smul₀ hc,β.symm_apply_apply]
  right_inv _ := by simp only [β.apply_symm_apply,smul_inv_smul₀ hc]
  map_add' _ _ := by rw [map_add,smul_add]
  map_smul' t v := by
    change c • β (t • v) = σ t • (c • β v)
    rw [β.map_smulₛₗ]
    exact smul_comm _ _ _

end IET.Split
end
