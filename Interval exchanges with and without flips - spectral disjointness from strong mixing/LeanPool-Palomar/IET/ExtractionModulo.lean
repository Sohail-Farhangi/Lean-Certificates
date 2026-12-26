module

public import IET.ExtractionMeasurableClear

/-! # Reading a Laurent matrix equality by row tests in the target fibre -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Coefficient
open scoped Matrix

variable {X G K a b m r : Type*} [AddCommGroup G] [Field K]
    [Fintype b] {φ : Laurent G →+* K}
    {σ : G → G} {τ : K ≃+* K}

/-- Pullback by a pure monomial substitution on coefficients. -/
def Pulls (φ : Laurent G →+* K) (σ : G → G) (τ : K ≃+* K) : Prop :=
  ∀ f, φ (AddMonoidAlgebra.mapDomain σ f) = τ (φ f)

theorem Pulls.mulVec (h : Pulls φ σ τ) (P : Matrix a b (Laurent G)) (v : b → K) :
    (P.map (AddMonoidAlgebra.mapDomain σ)).map φ *ᵥ v =
      τ ∘ (P.map φ *ᵥ (τ.symm ∘ v)) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Function.comp_apply,h _,map_sum,
    map_mul,RingEquiv.apply_symm_apply]

theorem pull_smul (τ : K ≃+* K) (t : K) (v : a → K) :
    τ ∘ (t • v) = τ t • (τ ∘ v) := by
  funext i
  exact map_mul τ t (v i)

theorem pull_cancel (τ : K ≃+* K) (v : a → K) : τ.symm ∘ (τ ∘ v) = v := by
  funext i
  exact τ.symm_apply_apply _

theorem pull_ne (τ : K ≃+* K) {v : a → K} (h : v ≠ 0) : τ ∘ v ≠ 0 := by
  intro he
  exact h (funext fun i => τ.injective ((congrFun he i).trans (map_zero τ).symm))

variable [Fintype a]

/-- Row separation can be used on the entire ambient space, with the
kernel of the transported row matrix as the denominator. -/
theorem modulo_of_rows
    {D : Matrix m a (Laurent G)} {q q' z : Laurent G}
    {P Q : Matrix a r (Laurent G)}
    (hq : φ q ≠ 0) (hq' : φ q' ≠ 0)
    (he : ∀ j, D.map φ *ᵥ ((φ q)⁻¹ • (P.map φ).col j) =
      φ z • (D.map φ *ᵥ ((φ q')⁻¹ • (Q.map φ).col j)))
    (hn : ∃ j, D.map φ *ᵥ ((φ q)⁻¹ • (P.map φ).col j) ≠ 0) :
    ∃ U V : Submodule K (a → K), Modulo φ U V D q q' z P Q := by
  obtain ⟨j,hj⟩ := hn
  refine ⟨(D.map φ).mulVecLin.ker,⊤,hq,hq',le_top,fun _ _ => Iff.rfl,?_,j,trivial,hj⟩
  intro i
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVec_sub,
    Matrix.mulVec_smul _ (φ z),he,sub_self]

variable [Fintype r] [DecidableEq r]

theorem column_ne {P : (r → K) →ₗ[K] (m → K)} (hn : P ≠ 0) {c : K} (hc : c ≠ 0) :
    ∃ j : r, P (c • Pi.single j 1) ≠ 0 := by
  by_contra! h
  apply hn
  apply (Pi.basisFun K r).ext
  intro j
  rw [Pi.basisFun_apply,LinearMap.zero_apply]
  exact (smul_eq_zero.mp ((map_smul P c _).symm.trans (h j))).resolve_left hc

end IET.Extraction
end
