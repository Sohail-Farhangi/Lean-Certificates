module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The rational test subquotient and its dual
The ambient K-algebra R can be the algebra of germs for the almost-everywhere
filter on the good fibres. The K-linear map f is the trace pairing with the
backward density. Only the test matrices and the rational coefficients lie over K.
-/

@[expose] public section

noncomputable section

namespace IET.QuotientLine

variable {K M N R : Type*} [Field K] [CommRing R] [Algebra K R] [Nontrivial R]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- V consists exactly of the tests whose values are rational scalars. -/
def V (f : M →ₗ[K] R) : Submodule K M :=
  (LinearMap.range (Algebra.linearMap K R)).comap f

omit [Nontrivial R] in
theorem mem_V {f : M →ₗ[K] R} {x : M} :
    x ∈ V f ↔ ∃ q : K, algebraMap K R q = f x := Iff.rfl

omit [Nontrivial R] in
theorem ker_le_V (f : M →ₗ[K] R) : f.ker ≤ V f := by
  intro x hx
  exact ⟨0, (map_zero (algebraMap K R)).trans (LinearMap.mem_ker.mp hx).symm⟩

/-- The rational function represented by a test. -/
def coord (f : M →ₗ[K] R) : V f →ₗ[K] K :=
  ((LinearEquiv.ofInjective (Algebra.linearMap K R)
    (FaithfulSMul.algebraMap_injective K R)).symm.toLinearMap).comp
      ((f.domRestrict (V f)).codRestrict _ (fun x ↦ x.property))

theorem coord_spec (f : M →ₗ[K] R) (x : V f) :
    algebraMap K R (coord f x) = f x := by
  let e := LinearEquiv.ofInjective (Algebra.linearMap K R)
    (FaithfulSMul.algebraMap_injective K R)
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f x,x.property⟩)

theorem coord_ker (f : M →ₗ[K] R) :
    (coord f).ker = f.ker.comap (V f).subtype := by
  ext x
  change coord f x = 0 ↔ f x = 0
  rw [← (FaithfulSMul.algebraMap_injective K R).eq_iff, coord_spec, map_zero]

omit [Nontrivial R] in
/-- Divide the nonzero Laurent relation by its scalar side to obtain a frame.
There is no assertion that this representative spans an invariant line. -/
theorem exists_frame {f : M →ₗ[K] R} (x : M) (q : K) (hq : q ≠ 0)
    (hx : f x = algebraMap K R q) : ∃ x₀ : M, f x₀ = 1 := by
  refine ⟨q⁻¹ • x, ?_⟩
  rw [map_smul, hx, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hq, map_one]

theorem coord_surj (f : M →ₗ[K] R) {x₀ : M} (hx : f x₀ = 1) :
    Function.Surjective (coord f) := by
  intro q
  have h : f (q • x₀) = algebraMap K R q := by
    rw [map_smul, hx, Algebra.smul_def, mul_one]
  refine ⟨⟨q • x₀, q, h.symm⟩, ?_⟩
  apply FaithfulSMul.algebraMap_injective K R
  rw [coord_spec]
  exact h

/-- The quotient V/U is canonically identified with the field. -/
def testLine (f : M →ₗ[K] R) {x₀ : M} (hx : f x₀ = 1) :
    (V f ⧸ (coord f).ker) ≃ₗ[K] K :=
  (coord f).quotKerEquivOfSurjective (coord_surj f hx)

theorem test_finrank (f : M →ₗ[K] R) {x₀ : M} (hx : f x₀ = 1) :
    Module.finrank K (V f ⧸ (coord f).ker) = 1 := by
  rw [(testLine f hx).finrank_eq, Module.finrank_self]

/-- The upper space of the dual quotient: the annihilator of U = ker f. -/
def dualV (D : N ≃ₗ[K] Module.Dual K M) (f : M →ₗ[K] R) : Submodule K N :=
  f.ker.dualAnnihilator.comap D.toLinearMap

omit [Nontrivial R] in
theorem mem_dualV {D : N ≃ₗ[K] Module.Dual K M} {f : M →ₗ[K] R} {y : N} :
    y ∈ dualV D f ↔ ∀ x, f x = 0 → D y x = 0 :=
  Submodule.mem_dualAnnihilator _

/-- A dual coordinate is evaluation at any representative of the scalar 1. -/
def dualCoord (D : N ≃ₗ[K] Module.Dual K M) (f : M →ₗ[K] R) (x₀ : M) :
    dualV D f →ₗ[K] K where
  toFun y := D y x₀
  map_add' y z := by simp
  map_smul' c y := by simp

omit [Nontrivial R] in
theorem factor_through {D : N ≃ₗ[K] Module.Dual K M} {f : M →ₗ[K] R} {x₀ : M}
    (hx : f x₀ = 1) (y : dualV D f) (x : M) (q : K) (he : f x = algebraMap K R q) :
    D y x = q * dualCoord D f x₀ y := by
  have hz : f (x - q • x₀) = 0 := by
    rw [map_sub, he, map_smul, hx, Algebra.smul_def, mul_one, sub_self]
  have hh := mem_dualV.mp y.property _ hz
  rw [map_sub, map_smul, sub_eq_zero] at hh
  exact hh

omit [Nontrivial R] in
theorem dualCoord_ker (D : N ≃ₗ[K] Module.Dual K M) (f : M →ₗ[K] R)
    {x₀ : M} (hx : f x₀ = 1) :
    (dualCoord D f x₀).ker =
      (V f).dualAnnihilator.comap (D.toLinearMap.comp (dualV D f).subtype) := by
  ext y
  rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator, LinearMap.mem_ker]
  constructor
  · intro h x hV
    obtain ⟨q, hq⟩ := mem_V.mp hV
    change D y x = 0
    rw [factor_through hx y x q hq.symm, h, mul_zero]
  · intro h
    exact h x₀ (mem_V.mpr ⟨1, (map_one _).trans hx.symm⟩)

theorem dualCoord_surj (D : N ≃ₗ[K] Module.Dual K M) (f : M →ₗ[K] R)
    {x₀ : M} (hx : f x₀ = 1) : Function.Surjective (dualCoord D f x₀) := by
  obtain ⟨φ,hφ⟩ := (coord f).exists_extend
  have h (x : V f) : φ x = coord f x := LinearMap.congr_fun hφ x
  let z := D.symm φ
  have hz : z ∈ dualV D f := by
    apply mem_dualV.mpr
    intro x hx'
    let v : V f := ⟨x,ker_le_V f (LinearMap.mem_ker.mpr hx')⟩
    rw [show D z = φ from D.apply_symm_apply _]
    change φ v = 0
    rw [h]
    apply FaithfulSMul.algebraMap_injective K R
    rw [coord_spec, map_zero]
    exact hx'
  have ho : dualCoord D f x₀ ⟨z,hz⟩ = 1 := by
    let v : V f := ⟨x₀,mem_V.mpr ⟨1, (map_one _).trans hx.symm⟩⟩
    change D z v = 1
    rw [show D z = φ from D.apply_symm_apply _, h]
    apply FaithfulSMul.algebraMap_injective K R
    rw [coord_spec, map_one]
    exact hx
  intro q
  exact ⟨q • (⟨z,hz⟩ : dualV D f), by rw [map_smul, ho, smul_eq_mul, mul_one]⟩

/-- The quotient Uᗮ/Vᗮ is also a line, without asserting any invariant complement. -/
def dualLine (D : N ≃ₗ[K] Module.Dual K M) (f : M →ₗ[K] R) {x₀ : M} (hx : f x₀ = 1) :
    (dualV D f ⧸ (dualCoord D f x₀).ker) ≃ₗ[K] K :=
  (dualCoord D f x₀).quotKerEquivOfSurjective (dualCoord_surj D f hx)

theorem dual_finrank (D : N ≃ₗ[K] Module.Dual K M) (f : M →ₗ[K] R)
    {x₀ : M} (hx : f x₀ = 1) :
    Module.finrank K (dualV D f ⧸ (dualCoord D f x₀).ker) = 1 := by
  rw [(dualLine D f hx).finrank_eq, Module.finrank_self]

end IET.QuotientLine

end
