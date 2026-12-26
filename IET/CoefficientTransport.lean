module

public import IET.Coefficient
public import Mathlib.Tactic.FieldSimp

/-! # From nonzero transport on a subquotient to a Laurent identity

The field can be the rational function field of the exponent lattice. The
Laurent algebra is supplied with a faithful map into the field. The criterion
below tests equality modulo the denominator subspace, not equality of lifts.
-/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Matrix

namespace IET.Coefficient

variable {G F a b m r : Type*} [AddCommGroup G] [Field F] [Fintype a]

/-- A finite list of columns transforms by two lifted maps with denominators
q and q'. The two answers agree modulo U after twisting by λ. At least one
image is nonzero in V/U. The rows D distinguish this quotient. -/
def Modulo (φ : Laurent G →+* F) (U V : Submodule F (a → F))
    (D : Matrix m a (Laurent G)) (q q' z : Laurent G)
    (X Y : Matrix a r (Laurent G)) : Prop :=
  let L (j : r) := (φ q)⁻¹ • (X.map φ).col j
  let N (j : r) := (φ q')⁻¹ • (Y.map φ).col j
  φ q ≠ 0 ∧ φ q' ≠ 0 ∧ U ≤ V ∧
    (∀ v ∈ V, (D.map φ) *ᵥ v = 0 ↔ v ∈ U) ∧
    (∀ j, L j - φ z • N j ∈ U) ∧
    (∃ j, L j ∈ V ∧ L j ∉ U)

theorem Modulo.clear {φ : Laurent G →+* F} (hi : Function.Injective φ)
    {U V : Submodule F (a → F)} {D : Matrix m a (Laurent G)} {q q' z : Laurent G}
    {X Y : Matrix a r (Laurent G)} (h : Modulo φ U V D q q' z X Y) :
    q' • (D * X) ≠ 0 ∧ q' • (D * X) = z • (q • (D * Y)) := by
  let L (j : r) := (φ q)⁻¹ • (X.map φ).col j
  let N (j : r) := (φ q')⁻¹ • (Y.map φ).col j
  obtain ⟨hq, hq', hUV, hD, hd, j, hv, hu⟩ := h
  have hl (i : m) (k : r) :
      ((D.map φ) *ᵥ L k) i = (φ q)⁻¹ * φ ((D * X) i k) := by
    unfold L
    rw [Matrix.mulVec_smul, ← Matrix.col_mul_eq_mulVec_col, ← Matrix.map_mul]
    rfl
  have hn (i : m) (k : r) :
      ((D.map φ) *ᵥ N k) i = (φ q')⁻¹ * φ ((D * Y) i k) := by
    unfold N
    rw [Matrix.mulVec_smul, ← Matrix.col_mul_eq_mulVec_col, ← Matrix.map_mul]
    rfl
  constructor
  · intro hz
    apply hu
    apply (hD _ hv).mp
    funext i
    rw [hl]
    have hi' := congrArg φ (congrArg (fun M : Matrix m r (Laurent G) => M i j) hz)
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.zero_apply, map_zero] at hi'
    rw [(mul_eq_zero.mp hi').resolve_left hq', mul_zero]
    rfl
  · apply Matrix.ext
    intro i k
    have he : (D.map φ) *ᵥ (L k - φ z • N k) = 0 :=
      (hD _ (hUV (hd k))).mpr (hd k)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul _ (φ z) (N k), sub_eq_zero] at he
    have he' := congrFun he i
    rw [hl, Pi.smul_apply, smul_eq_mul, hn] at he'
    apply hi
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
    field_simp at he'
    simpa only [mul_assoc, mul_comm, mul_left_comm] using he'

variable [Fintype b]

/-- A twisted intertwining equality on the quotient yields the nonzero
Laurent matrix identity used in the finite-menu argument. -/
theorem Modulo.cleared {φ : Laurent G →+* F} (hi : Function.Injective φ)
    {U V : Submodule F (a → F)} {A : Matrix a a (Laurent G)} {B : Matrix b b (Laurent G)}
    {q : Laurent G} {P : Matrix a b (Laurent G)} {R : Matrix b r (Laurent G)}
    {q' : Laurent G} {P' : Matrix a b (Laurent G)} {D' : Matrix m a (Laurent G)}
    {c : ℂ} {p : G}
    (h : Modulo φ U V D' q q' (AddMonoidAlgebra.single p c) (A * (P * R)) (P' * (B * R))) :
    Cleared A B q P R q' P' D' c p := by
  unfold Cleared
  simp only [Matrix.mul_assoc]
  exact h.clear hi


/-- Over a finite measure preserving base, with finite coefficient alphabets
for the two long products, no escaping scalar can give nonzero twisted
transport on subquotients equipped with the stated Laurent lift and tests.
The subspaces at the target may vary with time. -/
theorem transport_obstruction
    [Countable G] [Finite m] [Finite r]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {S : X → X}
    (hS : MeasurePreserving S μ μ)
    {φ : Laurent G →+* F} (hi : Function.Injective φ)
    {K : Set ℂ} (hK : K.Finite)
    (A : X → ℕ → Matrix a a (Laurent G)) (B : X → ℕ → Matrix b b (Laurent G))
    (q : X → Laurent G) (P : X → Matrix a b (Laurent G))
    (R : X → Matrix b r (Laurent G)) (D : X → Matrix m a (Laurent G))
    (hq : ∀ g, Measurable (fun x => (q x).coeff g))
    (hP : ∀ i j g, Measurable (fun x => (P x i j).coeff g))
    (hD : ∀ i j g, Measurable (fun x => (D x i j).coeff g))
    (hA : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → ∀ i j g, (A x n i j).coeff g ∈ K)
    (hB : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → ∀ i j g, (B x n i j).coeff g ∈ K) :
    ∀ᵐ x ∂μ, ∀ (p : ℕ → G) (σ : ℕ → G → G) (c : ℕ → ℂ), Escapes c →
      ¬ (∀ n : ℕ, 0 < n → ∃ U V : Submodule F (a → F), Modulo φ U V
        ((D (S^[n] x)).map (AddMonoidAlgebra.mapDomain (σ n)))
        (q x) (AddMonoidAlgebra.mapDomain (σ n) (q (S^[n] x)))
        (AddMonoidAlgebra.single (p n) (c n))
        (A x n * (P x * R x))
        (((P (S^[n] x)).map (AddMonoidAlgebra.mapDomain (σ n))) * (B x n * R x))) := by
  filter_upwards [finite_coefficient_obstruction hS hK A B q P R D hq hP hD hA hB]
    with x hx
  intro p σ c hc he
  apply hx p σ c hc
  intro n hn
  obtain ⟨U, V, h⟩ := he n hn
  exact h.cleared hi

end IET.Coefficient
end
