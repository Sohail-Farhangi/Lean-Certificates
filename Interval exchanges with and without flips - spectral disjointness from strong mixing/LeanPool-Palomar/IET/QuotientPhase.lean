module

public import IET.BoundaryRational
public import IET.QuotientGerm
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The rational subquotient on good phases
Use adapted coordinates on the full lattice. Every coordinate law is atomless;
the argument does not use absolute continuity. The target is written in source
coordinates after the monomial pullback. This is a fibrewise construction; it
does not by itself provide measurable frames as the state varies.
-/

@[expose] public section

noncomputable section

namespace IET.QuotientLine

open Filter MeasureTheory

/-- On outer products the right-hand action is the transpose of D on columns.
Taking D equal to the transpose of the phase-inverted matrix gives the tensor action. -/
theorem tensor_pure {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (B D : (Matrix n n K)ˣ) (v w : n → K) :
    tensorAction B D (Matrix.vecMulVec v w) =
      Matrix.vecMulVec (B.val.mulVec v) (D.val.transpose.mulVec w) := by
  rw [tensorAction_apply, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mulVec_transpose]

abbrev Polys (k : ℕ) := AddMonoidAlgebra ℂ (Fin k → ℤ)
abbrev Scalars (k : ℕ) := FractionRing (Polys k)

variable {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace Circle] [BorelSpace Circle] (μ : Fin k → Measure Circle)
  [∀ j, NullSingletonClass (μ j)] [∀ j, SigmaFinite (μ j)]
  (E : Set (Fin k → Circle))

def phaseLaw (hE : 0 < Measure.pi μ E) : Law (Polys k) (Fin k → Circle) where
  good := ae ((Measure.pi μ).restrict E)
  nonempty := by
    apply ae_neBot.mpr
    intro hz
    have h := congrArg (fun ν : Measure (Fin k → Circle) ↦ ν Set.univ) hz
    exact hE.ne' (by simpa using h)
  ev z := (Boundary.evaluation z).toRingHom
  regular p hp := ae_restrict_of_ae (Boundary.denominator_ne_zero μ hp)

/-- Given the finite polynomial identity on the good phases, exhibit the test
and tensor subquotients over the fraction field of the full Laurent ring.
No invariant representatives of either quotient are required. -/
theorem phase_quotient (hE : 0 < Measure.pi μ E)
    (P : Matrix n n (Polys k)) (q : Polys k) (hq : q ≠ 0)
    (J : (Fin k → Circle) → Matrix n n ℂ)
    (he : ∀ᵐ z ∂(Measure.pi μ).restrict E,
      (P.map (Boundary.evaluation z) * J z).trace = Boundary.evaluation z q)
    (B D : (Matrix n n (Scalars k))ˣ) (b : Scalars k) (hb : b ≠ 0) :
    let s := phaseLaw μ E hE
    letI := s.valuesAlgebra
    let J₀ := s.germs J
    let J₁ := b⁻¹ • (extend (Scalars k) s.Values n B.val * J₀ *
      extend (Scalars k) s.Values n D.val)
    let f := test (Scalars k) J₀
    let g := test (Scalars k) J₁
    let L := matrixStep B D b hb J₀ J₁ rfl
    ∃ (x₀ y₀ : Matrix n n (Scalars k)) (hx : f x₀ = 1) (hy : g y₀ = 1),
      Module.finrank (Scalars k) (V f ⧸ (coord f).ker) = 1 ∧
      Module.finrank (Scalars k) (dualV (tracePair (Scalars k) n) f ⧸
        (dualCoord (tracePair (Scalars k) n) f x₀).ker) = 1 ∧
      (∀ x, testLine g hy (onQuot _ _ L.testMap b⁻¹ L.test_scalar x) =
        b⁻¹ * testLine f hx x) ∧
      (∀ y, dualLine (tracePair (Scalars k) n) g hy
          (onQuot _ _ L.dualMap b (L.dual_scalar hx hy) y) =
        b * dualLine (tracePair (Scalars k) n) f hx y) := by
  let s := phaseLaw μ E hE
  let := s.valuesAlgebra
  have hr := s.trace_relation P q J he
  exact matrix_quotient B D b hb (s.germs J) _ rfl
    (P.map (algebraMap (Polys k) (Scalars k))) (algebraMap (Polys k) (Scalars k) q)
    ((map_ne_zero_iff _ (IsFractionRing.injective (Polys k) (Scalars k))).mpr hq) hr

end IET.QuotientLine

end
