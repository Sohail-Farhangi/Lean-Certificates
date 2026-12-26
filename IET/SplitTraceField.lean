module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Averaging algebraic elements without choosing roots

Extend the normalized field trace by linearity to an arbitrary projection
of the full field onto the base. The projection commutes with substitutions
preserving the base as a set, on the elements algebraic over the base.
No assertion of commutation on transcendental inputs is needed.
-/

@[expose] public section
noncomputable section
namespace IET.Split

open Polynomial

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem substitution_minpoly (σ : F ≃+* F) (τ : E ≃+* E)
    (hc : ∀ c : F, τ (algebraMap F E c) = algebraMap F E (σ c))
    {x : E} (hx : IsAlgebraic F x) :
    (minpoly F x).map (σ : F →+* F) = minpoly F (τ x) := by
  have hp : (algebraMap F E).comp σ.toRingHom = τ.toRingHom.comp (algebraMap F E) :=
    RingHom.ext fun c => (hc c).symm
  refine minpoly.eq_of_irreducible_of_monic ?_ ?_ ?_
  · rw [← mapEquiv_apply, MulEquiv.irreducible_iff]
    exact minpoly.irreducible hx.isIntegral
  · simpa using (map_aeval_eq_aeval_map hp (minpoly F x) x).symm
  · exact (minpoly.monic hx.isIntegral).map _

theorem average_exists (F E : Type*) [Field F] [Field E] [Algebra F E] [CharZero F] :
    ∃ P : E →ₗ[F] E, (∀ c : F, P (algebraMap F E c) = algebraMap F E c) ∧
      (∀ x : E, P x ∈ Set.range (algebraMap F E)) ∧
      ∀ (σ : F ≃+* F) (τ : E ≃+* E), (∀ c : F, τ (algebraMap F E c) = algebraMap F E (σ c)) →
      ∀ x : E, IsAlgebraic F x → P (τ x) = τ (P x) := by
  let A := algebraicClosure F E
  obtain ⟨p,hp⟩ := LinearMap.exists_extend (p := A.toSubalgebra.toSubmodule)
    (Algebra.normalizedTrace F A)
  let P := (Algebra.linearMap F E).comp p
  have hP (a : A) : P a = algebraMap F E (Algebra.normalizedTrace F A a) :=
    congrArg (algebraMap F E) (DFunLike.congr_fun hp a)
  have formula (x : E) (hx : IsAlgebraic F x) : P x =
      algebraMap F E (((minpoly F x).natDegree : F)⁻¹ * -(minpoly F x).nextCoeff) := by
    let a : A := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
    have he : minpoly F a = minpoly F x := (minpoly.algHom_eq A.val A.val.injective a).symm
    rw [show P x = _ from hP a,Algebra.normalizedTrace_minpoly,he,smul_eq_mul]
  refine ⟨P,?_,fun x => ⟨p x,rfl⟩,?_⟩
  · intro c
    exact (hP (algebraMap F A c)).trans
      (congrArg (algebraMap F E) (Algebra.normalizedTrace_algebraMap_apply_eq_self F A c))
  intro σ τ hc x hx
  have he := substitution_minpoly σ τ hc hx
  have hτ : IsAlgebraic F (τ x) := by
    rw [isAlgebraic_iff_isIntegral,← minpoly.ne_zero_iff,← he]
    exact (minpoly.monic hx.isIntegral).map σ.toRingHom |>.ne_zero
  rw [formula _ hτ,formula _ hx,← he,hc,Polynomial.nextCoeff_map_eq,
    Polynomial.natDegree_map_eq_of_injective σ.injective,map_mul σ,map_inv₀ σ,map_natCast σ,map_neg σ]
  rfl

end IET.Split
end
