module

public import IET.SplitAction
public import IET.ExtractionMeasurableClean

/-! # Passing between the generic frame matrices and the intrinsic affine problem -/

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

open scoped Matrix
variable {m n : ℕ}

theorem motion_matrix (α : (Fin m → K) ≃ₛₗ[(σ : K →+* K)] (Fin m → K)) :
    ∃ U : Matrix (Fin m) (Fin m) K, IsUnit U.det ∧ ∀ a, U *ᵥ (σ ∘ a) = α a := by
  let f : (Fin m → K) →ₗ[K] (Fin m → K) :=
    α.toLinearMap.comp (entries σ.symm (Fin m)).toLinearMap
  refine ⟨LinearMap.toMatrix' f,?_,fun v => ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
    intro a b hab
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at hab
    exact (entries σ.symm (Fin m)).injective (α.injective hab)
  · rw [LinearMap.toMatrix'_mulVec]
    change α (σ.symm ∘ σ ∘ v) = α v
    exact congrArg α (funext fun _ => σ.symm_apply_apply _)

theorem right_matrices
    (α : (Fin m → K) ≃ₛₗ[(σ : K →+* K)] (Fin m → K))
    (β : (Fin n → K) ≃ₛₗ[(σ : K →+* K)] (Fin n → K)) {c : K} (hc : c ≠ 0) :
    ∃ (U : Matrix (Fin m) (Fin m) K) (V : Matrix (Fin n) (Fin n) K),
      IsUnit U.det ∧ IsUnit V.det ∧
      ∀ f g : (Fin n → K) →ₗ[K] (Fin m → K), (∀ b, α (f b) = c • g (β b)) ↔
        U * (LinearMap.toMatrix' f).map σ * V⁻¹ = LinearMap.toMatrix' g := by
  obtain ⟨U,hu,h⟩ := motion_matrix α
  obtain ⟨V,hv,h'⟩ := motion_matrix (scaled β c hc)
  refine ⟨U,V,hu,hv,fun f g => ?_⟩
  have he (b : Fin n → K) :
      (U * (LinearMap.toMatrix' f).map σ) *ᵥ (σ ∘ b) = α (f b) := by
    rw [← Matrix.mulVec_mulVec]
    have hm : (LinearMap.toMatrix' f).map σ *ᵥ (σ ∘ b) = σ ∘ f b := by
      rw [← LinearMap.toMatrix'_mulVec f b]
      ext i
      simp only [Matrix.mulVec,dotProduct,Function.comp_apply,Matrix.map_apply,map_sum,map_mul]
    rw [hm,h]
  have he' (b : Fin n → K) :
      (LinearMap.toMatrix' g * V) *ᵥ (σ ∘ b) = c • g (β b) := by
    rw [← Matrix.mulVec_mulVec,h',LinearMap.toMatrix'_mulVec]
    exact map_smul g c (β b)
  constructor
  · intro ha
    have hh : U * (LinearMap.toMatrix' f).map σ = LinearMap.toMatrix' g * V := by
      apply Matrix.ext_of_mulVec_single
      intro i
      let b : Fin n → K := σ.symm ∘ Pi.single i 1
      have hi : Pi.single i 1 = σ ∘ b := funext fun _ => (σ.apply_symm_apply _).symm
      rw [hi,he,he',ha]
    rw [hh,V.mul_nonsing_inv_cancel_right _ hv]
  · intro hh b
    have hb := congrArg (fun M => M * V) hh
    rw [V.nonsing_inv_mul_cancel_right _ hv] at hb
    rw [← he,← he',hb]

theorem fixed_matrix [CharZero K]
    (W : Submodule K ((Fin n → K) →ₗ[K] (Fin m → K)))
    (p : (Fin n → K) →ₗ[K] (Fin m → K))
    (h : Clean (Algebra.adjoin K (Block W p : Set (Module.End K ((Fin m → K) × (Fin n → K)))))) :
    ∃ v : Matrix (Fin m) (Fin n) K,
      v - LinearMap.toMatrix' p ∈ W.map LinearMap.toMatrix'.toLinearMap ∧
      Frames.Generic.Infinitesimal (W.map LinearMap.toMatrix'.toLinearMap)
        (LinearMap.toMatrix' p) v := by
  obtain ⟨v,hv,ht⟩ := fixed_block W p h
  refine ⟨LinearMap.toMatrix' v,⟨v-p,hv,map_sub LinearMap.toMatrix' _ _⟩,?_⟩
  intro a b ha hb
  obtain ⟨a,rfl⟩ := LinearMap.toMatrix'.surjective a
  obtain ⟨b,rfl⟩ := LinearMap.toMatrix'.surjective b
  have hh (w : (Fin n → K) →ₗ[K] (Fin m → K))
      (hw : LinearMap.toMatrix' a * LinearMap.toMatrix' w -
        LinearMap.toMatrix' w * LinearMap.toMatrix' b ∈ W.map LinearMap.toMatrix'.toLinearMap) :
      a.comp w - w.comp b ∈ W := by
    obtain ⟨u,hu,he⟩ := hw
    suffices u = a.comp w - w.comp b by exact this ▸ hu
    apply LinearMap.toMatrix'.injective
    rw [map_sub,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp]
    exact he
  rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_comp,
    ht a b (fun w hw => hh w (ha _ ⟨_,hw,rfl⟩)) (hh _ hb)]

end IET.Split
end
