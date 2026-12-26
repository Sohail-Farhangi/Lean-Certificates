module

public import IET.QuotientLine

/-!
# Multiplier on the actual subquotients
Scalars at the two endpoints have already been identified by pullback.
The tests transform with multiplier b⁻¹; under the dual action it becomes b.
-/

@[expose] public section

noncomputable section

namespace IET.QuotientLine

variable {K M N R : Type*} [Field K] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The quotient map induced by a linear map intertwining the coordinates. -/
def onQuot (p : M →ₗ[K] K) (q : N →ₗ[K] K) (A : M →ₗ[K] N) (c : K)
    (h : ∀ x, q (A x) = c * p x) : (M ⧸ p.ker) →ₗ[K] (N ⧸ q.ker) :=
  p.ker.mapQ q.ker A (by
    intro x hx
    change q (A x) = 0
    rw [h, LinearMap.mem_ker.mp hx, mul_zero])

theorem onQuot_apply (p : M →ₗ[K] K) (q : N →ₗ[K] K)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (A : M →ₗ[K] N)
    (c : K) (h : ∀ x, q (A x) = c * p x) (x : M ⧸ p.ker) :
    q.quotKerEquivOfSurjective hq (onQuot p q A c h x) =
      c * p.quotKerEquivOfSurjective hp x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    rw [onQuot, Submodule.mapQ_apply, LinearMap.quotKerEquivOfSurjective_apply_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    exact h x

/-- Covariance and perfect pairing at one step. -/
structure Step (D : N ≃ₗ[K] Module.Dual K M) (f g : M →ₗ[K] R) (b : K) where
  A : M ≃ₗ[K] M
  B : N ≃ₗ[K] N
  nonzero : b ≠ 0
  cov : ∀ x, g (A x) = b⁻¹ • f x
  pairing : ∀ x y, D (B y) (A x) = D y x

namespace Step

variable {D : N ≃ₗ[K] Module.Dual K M} {f g : M →ₗ[K] R} {b : K}

theorem reverse (s : Step D f g b) (x : M) : f (s.A.symm x) = b • g x := by
  rw [← s.A.apply_symm_apply x, s.cov, smul_inv_smul₀ s.nonzero, s.A.symm_apply_apply]

theorem test_iff (s : Step D f g b) (x : M) : s.A x ∈ V g ↔ x ∈ V f := by
  rw [mem_V, mem_V]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨b*q, ?_⟩
    rw [map_mul, hq, ← Algebra.smul_def, s.cov, smul_inv_smul₀ s.nonzero]
  · rintro ⟨q,hq⟩
    exact ⟨b⁻¹*q, by rw [map_mul, hq, ← Algebra.smul_def, s.cov]⟩

theorem dual_iff (s : Step D f g b) (y : N) :
    s.B y ∈ dualV D g ↔ y ∈ dualV D f := by
  rw [mem_dualV, mem_dualV]
  constructor
  · intro h x hx
    rw [← s.pairing x y]
    exact h _ (by rw [s.cov, hx, smul_zero])
  · intro h x hx
    rw [← s.A.apply_symm_apply x, s.pairing]
    exact h _ (by rw [s.reverse, hx, smul_zero])

def testMap (s : Step D f g b) : V f →ₗ[K] V g :=
  (s.A.toLinearMap.domRestrict (V f)).codRestrict (V g) fun x ↦ (s.test_iff _).mpr x.property

def dualMap (s : Step D f g b) : dualV D f →ₗ[K] dualV D g :=
  (s.B.toLinearMap.domRestrict (dualV D f)).codRestrict (dualV D g) fun y ↦
    (s.dual_iff _).mpr y.property

variable [Nontrivial R]

theorem test_scalar (s : Step D f g b) (x : V f) :
    coord g (s.testMap x) = b⁻¹ * coord f x := by
  apply FaithfulSMul.algebraMap_injective K R
  rw [coord_spec, map_mul, coord_spec, ← Algebra.smul_def]
  exact s.cov x

omit [Nontrivial R] in
theorem dual_scalar (s : Step D f g b) {x₀ y₀ : M} (hx : f x₀ = 1) (hy : g y₀ = 1)
    (y : dualV D f) :
    dualCoord D g y₀ (s.dualMap y) = b * dualCoord D f x₀ y := by
  change D (s.B y) y₀ = _
  rw [← s.A.apply_symm_apply y₀, s.pairing]
  exact factor_through hx y _ b (by rw [s.reverse, hy, Algebra.smul_def, mul_one])

/-- On equivalence classes of tests the quotient multiplier is b⁻¹. -/
theorem inverse_multiplier (s : Step D f g b) {x₀ y₀ : M} (hx : f x₀ = 1) (hy : g y₀ = 1)
    (x : V f ⧸ (coord f).ker) :
    testLine g hy (onQuot _ _ s.testMap b⁻¹ s.test_scalar x) =
      b⁻¹ * testLine f hx x :=
  onQuot_apply (coord f) (coord g) (coord_surj f hx) (coord_surj g hy)
    s.testMap b⁻¹ s.test_scalar x

/-- The tensor action on the quotient of annihilators has multiplier b. -/
theorem multiplier (s : Step D f g b) {x₀ y₀ : M} (hx : f x₀ = 1) (hy : g y₀ = 1)
    (y : dualV D f ⧸ (dualCoord D f x₀).ker) :
    dualLine D g hy (onQuot _ _ s.dualMap b (s.dual_scalar hx hy) y) =
      b * dualLine D f hx y :=
  onQuot_apply _ _ (dualCoord_surj D f hx) (dualCoord_surj D g hy)
    s.dualMap b (s.dual_scalar hx hy) y

end Step

end IET.QuotientLine

end
