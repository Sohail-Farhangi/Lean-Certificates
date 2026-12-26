module

public import IET.ExtractionModulo

/-! # Comparing a twisted Hom map on the spans of selected representatives

Only a section of the source quotient is used as the test columns. The
products may act on redundant ambient coordinates; they need only be
correct when tested on sections by the quotient maps.
-/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Coefficient
open scoped Matrix

variable {X G K a b m r : Type*} [AddCommGroup G] [Field K]
    [Fintype a] [Fintype b] {φ : Laurent G →+* K}
    {σ : G → G} {τ : K ≃+* K}

/-- The long ambient matrix implements the indicated map on the section.
The automorphism is pullback, i.e. from target coordinates to source. -/
def Realizes (φ : Laurent G →+* K) (τ : K ≃+* K) (A : Matrix a a (Laurent G))
    (L : (m → K) →ₗ[K] (a → K)) (D' : (a → K) →ₗ[K] (m → K))
    (α : (m → K) → (m → K)) : Prop :=
  ∀ v, D' (τ.symm ∘ ((A.map φ) *ᵥ L v)) = α v

variable [Fintype r] [DecidableEq r]

set_option maxHeartbeats 800000 in
theorem modulo_of_twisted
    {A : Matrix a a (Laurent G)} {B : Matrix b b (Laurent G)}
    {L : (m → K) →ₗ[K] (a → K)} {L' : (m → K) →ₗ[K] (a → K)}
    {C : (b → K) →ₗ[K] (r → K)} {C' : (b → K) →ₗ[K] (r → K)}
    {D' : (a → K) →ₗ[K] (m → K)} {S : (r → K) →ₗ[K] (b → K)}
    {α : (m → K) → (m → K)} {β : (r → K) → (r → K)}
    {T T' : (r → K) →ₗ[K] (m → K)}
    {q q' d' s z : Laurent G} {P P' : Matrix a b (Laurent G)}
    {D : Matrix m a (Laurent G)} {R : Matrix b r (Laurent G)}
    (h : Pulls φ σ τ) (ha : Realizes φ τ A L D' α) (hb : Realizes φ τ B S C' β)
    (hC : ∀ v, C (S v) = v) (hD : ∀ v, D' (L' v) = v)
    (hq : φ q ≠ 0) (hq' : φ q' ≠ 0) (hd : φ d' ≠ 0) (hs : φ s ≠ 0)
    (hp : ∀ v, P.map φ *ᵥ v = φ q • L (T (C v)))
    (hp' : ∀ v, P'.map φ *ᵥ v = φ q' • L' (T' (C' v)))
    (hr : ∀ v, R.map φ *ᵥ v = φ s • S v)
    (hw : ∀ v, D.map φ *ᵥ v = φ d' • D' v)
    (ht : ∀ v, α (T v) = τ.symm (φ z) • T' (β v))
    (hn : T ≠ 0) (hi : Function.Injective α) (h₀ : α 0 = 0) :
    ∃ U V : Submodule K (a → K), Modulo φ U V
      (D.map (AddMonoidAlgebra.mapDomain σ)) q (AddMonoidAlgebra.mapDomain σ q') z
      (A * (P * R)) (P'.map (AddMonoidAlgebra.mapDomain σ) * (B * R)) := by
  let u (j : r) := φ s • Pi.single j (1 : K)
  have hcol (j : r) : (R.map φ).col j = S (u j) := by
    rw [← Matrix.mulVec_single_one,hr]
    exact (map_smul S _ _).symm
  have hh : τ (φ q') ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr hq'
  have hleft (j : r) :
      (D.map (AddMonoidAlgebra.mapDomain σ)).map φ *ᵥ
          ((φ q)⁻¹ • ((A * (P * R)).map φ).col j) =
        τ ∘ (φ d' • α (T (u j))) := by
    rw [h.mulVec,Matrix.map_mul,Matrix.map_mul,Matrix.col_mul_eq_mulVec_col,
      Matrix.col_mul_eq_mulVec_col,hcol,hp,hC,Matrix.mulVec_smul,inv_smul_smul₀ hq,hw,ha]
  have hright (j : r) :
      (D.map (AddMonoidAlgebra.mapDomain σ)).map φ *ᵥ
        ((φ (AddMonoidAlgebra.mapDomain σ q'))⁻¹ •
          ((P'.map (AddMonoidAlgebra.mapDomain σ) * (B * R)).map φ).col j) =
        τ ∘ (φ d' • T' (β (u j))) := by
    rw [h.mulVec,Matrix.map_mul,Matrix.map_mul,Matrix.col_mul_eq_mulVec_col,
      Matrix.col_mul_eq_mulVec_col,hcol,h.mulVec,hp',hb,pull_smul τ (φ q'),h q',
      inv_smul_smul₀ hh,pull_cancel,hw,hD]
  refine modulo_of_rows hq (by rw [h q']; exact hh) (fun j => ?_) ?_
  · rw [hleft,hright,ht,smul_comm (φ d'),pull_smul, RingEquiv.apply_symm_apply]
  · obtain ⟨j,hj⟩ := column_ne hn hs
    refine ⟨j,?_⟩
    rw [hleft]
    exact pull_ne τ (smul_ne_zero hd (fun he => hj (hi (he.trans h₀.symm))))

end IET.Extraction
end
