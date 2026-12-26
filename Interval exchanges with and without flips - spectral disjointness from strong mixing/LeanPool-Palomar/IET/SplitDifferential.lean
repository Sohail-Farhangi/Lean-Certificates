module

public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! # Derivations detect transcendence

In a finitely generated characteristic-zero field extension, the common
kernel of the derivations vanishing on the base is algebraic over the base.
We need only one direction. We translate each member of a transcendence
basis by the same dual number and extend across the remaining finite
separable extension.
-/

@[expose] public section
noncomputable section
namespace IET.Split

open MvPolynomial
open scoped nonZeroDivisors

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

set_option maxHeartbeats 600000 in
theorem rational_derivation (F ι K : Type*) [Field F] [Field K]
    [Algebra F K] [Algebra (MvPolynomial ι F) K] [IsScalarTower F (MvPolynomial ι F) K]
    [IsFractionRing (MvPolynomial ι F) K] :
    ∃ D : Derivation ℤ K K, (∀ a : F, D (algebraMap F K a) = 0) ∧
      ∀ i : ι, D (algebraMap (MvPolynomial ι F) K (X i)) = 1 := by
  let R := MvPolynomial ι F
  let t : ι → K := fun i => algebraMap R K (X i)
  let g : R →ₐ[F] TrivSqZeroExt K K := aeval (fun i : ι =>
    TrivSqZeroExt.inl (t i) + TrivSqZeroExt.inr (1 : K))
  let π := TrivSqZeroExt.fstHom F K K
  have hp : π.comp g = IsScalarTower.toAlgHom F R K := by
    ext i
    change π (aeval _ (X i)) = _
    rw [aeval_X]
    change t i + 0 = t i
    exact add_zero _
  have hu : ∀ r : R⁰, IsUnit (g.toRingHom r) := by
    intro r
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    change IsUnit ((π.comp g) r)
    rw [hp]
    exact IsLocalization.map_units K r
  let f : K →+* TrivSqZeroExt K K := IsLocalization.lift hu
  have he (r : R) : f (algebraMap R K r) = g r := IsLocalization.lift_eq hu r
  have hp' (x : K) : (f x).fst = x := by
    have eq : π.toRingHom.comp f = RingHom.id K := by
      apply IsFractionRing.ringHom_ext (A := R)
      intro r
      change π (f (algebraMap R K r)) = _
      rw [he]
      exact DFunLike.congr_fun hp r
    exact DFunLike.congr_fun eq x
  let D : K →ₗ[ℤ] K := ((TrivSqZeroExt.sndHom K K).toAddMonoidHom.comp
    f.toAddMonoidHom).toIntLinearMap
  have hD : ∀ x y, D (x*y) = x • D y + y • D x := by
    intro x y
    change (f (x*y)).snd = x • (f y).snd + y • (f x).snd
    rw [map_mul,TrivSqZeroExt.snd_mul,hp',hp']
    change x * (f y).snd + (f x).snd * y = x * (f y).snd + y * (f x).snd
    rw [mul_comm _ y]
  refine ⟨Derivation.mk' D hD,?_,?_⟩
  · intro c
    change (f (algebraMap F K c)).snd = 0
    rw [IsScalarTower.algebraMap_apply F R K, he, g.commutes]
    rfl
  · intro i
    change (f (algebraMap R K (X i))).snd = 1
    rw [he]
    unfold g
    rw [aeval_X]
    exact zero_add _


open IntermediateField
open scoped Differential

theorem larger_base (s : Set E) (hs : adjoin F s = ⊤) (M : IntermediateField F E) :
    adjoin M s = ⊤ := by
  apply restrictScalars_injective F
  rw [restrictScalars_adjoin_eq_sup, hs, sup_top_eq, restrictScalars_top]

set_option maxHeartbeats 700000 in
theorem derivation_detects [CharZero E] (s : Set E) [Finite s] (hs : adjoin F s = ⊤)
    (x : E) (hx : ∀ D : Derivation ℤ E E, (∀ a : F, D (algebraMap F E a) = 0) → D x = 0) :
    IsAlgebraic F x := by
  by_contra h
  have h₁ : AlgebraicIndepOn F id ({x} : Set E) := by
    apply (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set E))).mpr
    exact h
  obtain ⟨b,hxb,hb⟩ := exists_isTranscendenceBasis_superset h₁
  let t : b → E := Subtype.val
  let M := adjoin F (Set.range t)
  have hbot : adjoin M s = ⊤ := larger_base s hs M
  have hfin : FiniteDimensional M E := by
    have ha : Algebra.IsAlgebraic M E := hb.isAlgebraic_field
    have hf : FiniteDimensional M (adjoin M s) :=
      finiteDimensional_adjoin (fun y _ => (ha.isAlgebraic y).isIntegral)
    rw [hbot] at hf
    exact (IntermediateField.topEquiv.toLinearEquiv).finiteDimensional
  let K := FractionRing (MvPolynomial b F)
  let e : K ≃ₐ[F] M := hb.1.aevalEquivField
  obtain ⟨D,hc,ht⟩ := rational_derivation F b K
  let : Differential K := ⟨D⟩
  let : Differential M := Differential.equiv e.symm.toRingEquiv
  have hd (a : K) : (e a)′ = e (D a) := by
    change e (D (e.symm (e a))) = _
    rw [AlgEquiv.symm_apply_apply]
  have hc' (a : F) : (algebraMap F M a)′ = 0 := by
    rw [← e.commutes, hd, hc, map_zero]
  let : Differential E := Differential.differentialFiniteDimensional M E
  have := Differential.differentialAlgebraFiniteDimensional (F := M) (K := E)
  have hcE (a : F) : (algebraMap F E a)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply F M E, deriv_algebraMap, hc',map_zero]
  let i : b := ⟨x,hxb (Set.mem_singleton _)⟩
  have he : algebraMap M E (e (algebraMap (MvPolynomial b F) K (X i))) = x := by
    exact (hb.1.aevalEquivField_algebraMap_apply_coe (X i)).trans (aeval_X t i)
  have hz : x′ = 1 := by
    rw [← he,deriv_algebraMap,hd,ht,map_one,map_one]
  exact one_ne_zero (hz.symm.trans (hx Differential.deriv hcE))

end IET.Split
end
