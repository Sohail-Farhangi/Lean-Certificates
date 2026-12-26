module

public import IET.QuotientTransport
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Trace pairing and the two transports
D denotes the transpose of the phase-inverted matrix B. The algebraic argument
uses no relation between B and D except that both are invertible.
-/

@[expose] public section

noncomputable section

namespace IET.QuotientLine

variable {K R n : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype n]

/-- No complex conjugation is inserted in this pairing. -/
def traceDual (K n : Type*) [Field K] [Fintype n] :
    Matrix n n K →ₗ[K] Module.Dual K (Matrix n n K) where
  toFun M :=
    { toFun := fun P ↦ (P * M).trace
      map_add' := by intro P Q; rw [Matrix.add_mul, Matrix.trace_add]
      map_smul' := by intro c P; rw [Matrix.smul_mul, Matrix.trace_smul]; rfl }
  map_add' M N := by
    ext P
    change (P * (M + N)).trace = (P * M).trace + (P * N).trace
    rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c M := by
    ext P
    change (P * (c • M)).trace = c • (P * M).trace
    rw [Matrix.mul_smul, Matrix.trace_smul]

def tracePair (K n : Type*) [Field K] [Fintype n] :
    Matrix n n K ≃ₗ[K] Module.Dual K (Matrix n n K) := by
  have hi : Function.Injective (traceDual K n) :=
    fun _ _ h ↦ Matrix.ext_iff_trace_mul_left.mpr fun x ↦ LinearMap.congr_fun h x
  exact LinearEquiv.ofBijective (traceDual K n)
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp hi⟩

theorem tracePair_apply (M P : Matrix n n K) :
    tracePair K n M P = (P * M).trace := rfl

omit [Algebra K R] in
theorem trace_change [DecidableEq n] (P M B D B' D' : Matrix n n R)
    (hB : B' * B = 1) (hD : D * D' = 1) :
    ((D' * P * B') * (B * M * D)).trace = (P * M).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (D' * P) B' B, hB,
    Matrix.mul_one, Matrix.trace_mul_cycle, ← Matrix.mul_assoc D D' P, hD, Matrix.one_mul]

variable [DecidableEq n]

/-- Extend the coefficients, retaining the variables in the full lattice. -/
def extend (K R n : Type*) [Field K] [CommRing R] [Algebra K R] [Fintype n] [DecidableEq n] :
    Matrix n n K →ₐ[K] Matrix n n R := (Algebra.ofId K R).mapMatrix

/-- A test P gives the germ tr(PJ). -/
def test (K : Type*) [Field K] [Algebra K R] (J : Matrix n n R) :
    Matrix n n K →ₗ[K] R where
  toFun P := (extend K R n P * J).trace
  map_add' P Q := by rw [map_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c P := by rw [map_smul, Matrix.smul_mul, Matrix.trace_smul]; rfl

def tensorAction (B D : (Matrix n n K)ˣ) : Matrix n n K ≃ₗ[K] Matrix n n K :=
  (B.mulLeftLinearEquiv K _).trans (D.mulRightLinearEquiv K)

theorem tensorAction_apply (B D : (Matrix n n K)ˣ) (M : Matrix n n K) :
    tensorAction B D M = B.val * M * D.val := rfl

/-- One step, after applying the invertible monomial pullback to the target.
The dual matrices are transported by B M D, the tests by D⁻¹ P B⁻¹. -/
def matrixStep (B D : (Matrix n n K)ˣ) (b : K) (hb : b ≠ 0)
    (J J' : Matrix n n R)
    (back : J' = b⁻¹ • (extend K R n B.val * J * extend K R n D.val)) :
    Step (tracePair K n) (test K J) (test K J') b where
  A := tensorAction D⁻¹ B⁻¹
  B := tensorAction B D
  nonzero := hb
  pairing P M := trace_change P M _ _ _ _ B.inv_val D.val_inv
  cov P := by
    change (extend K R n ((D⁻¹).val * P * (B⁻¹).val) * J').trace =
      b⁻¹ • (extend K R n P * J).trace
    rw [map_mul, map_mul, back, Matrix.mul_smul, Matrix.trace_smul]
    congr 1
    apply trace_change
    · rw [← map_mul, Units.inv_mul, map_one]
    · rw [← map_mul, Units.mul_inv, map_one]

/-- A single nonzero trace relation and the backward covariance suffice.
The source frame is obtained by dividing the witness by q; multiplying its
transport by b gives a target frame. Both subquotients and their scalar actions
are exhibited using the actual induced maps on quotient classes. -/
theorem matrix_quotient [Nontrivial R]
    (B D : (Matrix n n K)ˣ) (b : K) (hb : b ≠ 0)
    (J J' : Matrix n n R)
    (back : J' = b⁻¹ • (extend K R n B.val * J * extend K R n D.val))
    (P : Matrix n n K) (q : K) (hq : q ≠ 0)
    (relation : (extend K R n P * J).trace = algebraMap K R q) :
    let f := test K J
    let g := test K J'
    let s := matrixStep B D b hb J J' back
    ∃ (x₀ y₀ : Matrix n n K) (hx : f x₀ = 1) (hy : g y₀ = 1),
      Module.finrank K (V f ⧸ (coord f).ker) = 1 ∧
      Module.finrank K (dualV (tracePair K n) f ⧸ (dualCoord (tracePair K n) f x₀).ker) = 1 ∧
      (∀ x, testLine g hy (onQuot _ _ s.testMap b⁻¹ s.test_scalar x) =
        b⁻¹ * testLine f hx x) ∧
      (∀ y, dualLine (tracePair K n) g hy
          (onQuot _ _ s.dualMap b (s.dual_scalar hx hy) y) =
        b * dualLine (tracePair K n) f hx y) := by
  intro f g s
  obtain ⟨x₀,hx⟩ := exists_frame (f := f) P q hq relation
  have hy : g (b • s.A x₀) = 1 := by
    rw [map_smul, s.cov, smul_inv_smul₀ hb]
    exact hx
  exact ⟨x₀, _, hx, hy, test_finrank f hx, dual_finrank _ f hx,
    s.inverse_multiplier hx hy, s.multiplier hx hy⟩

end IET.QuotientLine

end
