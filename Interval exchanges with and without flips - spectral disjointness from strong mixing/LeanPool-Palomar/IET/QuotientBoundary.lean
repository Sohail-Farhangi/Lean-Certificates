module

public import IET.BoundaryMatrix
public import IET.QuotientPhase

/-!
# From the finite coefficient arrays to the rational test space
This combines the boundary proposition with the polynomial representation in
adapted coordinates. Joint measurability is used for the passage from the
fibrewise conclusion to the product law.
-/

@[expose] public section

noncomputable section

namespace IET.QuotientLine

open Filter Finset MeasureTheory Boundary

variable {k : ℕ} {Γ Z n : Type*} [AddCommGroup Γ] [MeasurableSpace Z]

def poly (s : Finset (Fin k → ℤ)) (c : (Fin k → ℤ) → ℂ) : Polys k :=
  ∑ a ∈ s, AddMonoidAlgebra.single a (c a)

def polyMat (s : Finset (Fin k → ℤ)) (P : (Fin k → ℤ) → Matrix n n ℂ) :
    Matrix n n (Polys k) :=
  Matrix.of fun i j ↦ poly s (fun a ↦ P a i j)

theorem poly_ne_zero (c : (Fin k → ℤ) → ℂ)
    (hc : (Function.support c).Finite) (hn : c ≠ 0) :
    poly hc.toFinset c ≠ 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  have hm : a ∈ hc.toFinset := hc.mem_toFinset.mpr ha
  intro he
  have h := congrArg (fun p : Polys k ↦ p.coeff a) he
  apply ha
  simpa [poly, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply, hm] using h

theorem eval_poly (s : Finset (Fin k → ℤ)) (c : (Fin k → ℤ) → ℂ) (z : Fin k → Circle) :
    evaluation z (poly s c) = ∑ a ∈ s, evalMonomial z (.ofAdd a) * c a := by
  unfold poly evaluation
  rw [map_sum]
  apply sum_congr rfl
  intro a _
  rw [AddMonoidAlgebra.lift_single, smul_eq_mul, mul_comm]

theorem laurent_sum {M : Type*} [AddCommGroup M] [Module ℂ M]
    (π : (Fin k → ℤ) →+ Γ) (w : (Fin k → ℤ) → ℂ) (P : (Fin k → ℤ) → M)
    (hp : (Function.support P).Finite) (χ : Phase Γ) :
    laurent π w P χ = ∑ a ∈ hp.toFinset, (w a * wave (π a) χ) • P a := by
  apply finsum_eq_sum_of_support_subset
  intro a h
  apply hp.mem_toFinset.mpr
  intro he
  apply h
  change P a = 0 at he
  simp [he]

theorem eval_laurent (π : (Fin k → ℤ) →+ Γ) (w : (Fin k → ℤ) → ℂ)
    (χ : Phase Γ) (z : Fin k → Circle)
    (h : ∀ a, evalMonomial z (.ofAdd a) = w a * wave (π a) χ)
    (c : (Fin k → ℤ) → ℂ) (hc : (Function.support c).Finite) :
    evaluation z (poly hc.toFinset c) = laurent π w c χ := by
  rw [eval_poly, laurent_sum π w c hc]
  simp only [h, smul_eq_mul]

theorem eval_laurent_matrix (π : (Fin k → ℤ) →+ Γ) (w : (Fin k → ℤ) → ℂ)
    (χ : Phase Γ) (z : Fin k → Circle)
    (h : ∀ a, evalMonomial z (.ofAdd a) = w a * wave (π a) χ)
    (P : (Fin k → ℤ) → Matrix n n ℂ) (hp : (Function.support P).Finite) :
    (polyMat hp.toFinset P).map (evaluation z) = laurent π w P χ := by
  rw [laurent_sum π w P hp]
  ext i j
  simp only [Matrix.map_apply, polyMat, Matrix.of_apply, eval_poly, h, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]

theorem trace_measurable [Fintype n] (π : (Fin k → ℤ) →+ Γ)
    (w : Z → (Fin k → ℤ) → ℂ) (hw : ∀ a, Measurable fun z ↦ w z a)
    (J : Z → Phase Γ → Matrix n n ℂ)
    (hJ : ∀ i j, Measurable (fun p : Z × Phase Γ ↦ J p.1 p.2 i j))
    (P : (Fin k → ℤ) → Matrix n n ℂ) (hp : (Function.support P).Finite)
    (q : (Fin k → ℤ) → ℂ) (hq : (Function.support q).Finite) :
    MeasurableSet {p : Z × Phase Γ |
      (laurent π (w p.1) P p.2 * J p.1 p.2).trace = laurent π (w p.1) q p.2} := by
  have hw' (a : Fin k → ℤ) : Measurable (fun p : Z × Phase Γ ↦ w p.1 a) :=
    (hw a).comp measurable_fst
  have hχ (a : Fin k → ℤ) : Measurable (fun p : Z × Phase Γ ↦ wave (π a) p.2) :=
    (wave (π a)).continuous.measurable.comp measurable_snd
  simp only [laurent_sum π _ P hp, laurent_sum π _ q hq, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply measurableSet_eq_fun
  · apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    apply Measurable.mul _ (hJ j i)
    exact Finset.measurable_fun_sum _ fun a _ ↦ ((hw' a).mul (hχ a)).mul measurable_const
  · exact Finset.measurable_fun_sum _ fun a _ ↦ ((hw' a).mul (hχ a)).mul measurable_const

variable [MeasurableSpace Circle] [Fintype n] [DecidableEq Γ] [Countable Γ]

/-- Fibrewise delta convolution, including the strip and integrability assumptions. -/
def GoodFibre (π : (Fin k → ℤ) →+ Γ) (r : Γ →+ ℝ) (H : ℝ)
    (K : (Fin k → ℤ) → Matrix n n ℂ) (σ : Measure (Phase Γ))
    (w : (Fin k → ℤ) → ℂ) (J : Phase Γ → Matrix n n ℂ) : Prop :=
  (∀ a b, w (a+b) = w a * w b) ∧
  (∀ i j, Integrable (fun χ ↦ J χ i j) σ) ∧
  (∀ t, matrixCoeff σ J t ≠ 0 → |r t| ≤ H) ∧
  ∀ t, (∑ᶠ v, w v * (K v * matrixCoeff σ J (t - π v)).trace) =
    if t = 0 then 1 else 0

/-- The hypothesis on the splitting says that good phases map nonsingularly into
the product law and that their monomials split into the twist and time characters. -/
theorem boundary_relation (π : (Fin k → ℤ) →+ Γ) (r : Γ →+ ℝ) (hr : Function.Injective r)
    (K : (Fin k → ℤ) → Matrix n n ℂ) (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|)
    (μ : Measure (Fin k → Circle)) (ν : Measure Z) (σ : Measure (Phase Γ))
    [IsProbabilityMeasure σ] [σ.IsMulLeftInvariant]
    (w : Z → (Fin k → ℤ) → ℂ) (hw : ∀ a, Measurable fun z ↦ w z a)
    (J : Z → Phase Γ → Matrix n n ℂ)
    (hJ : ∀ i j, Measurable (fun p : Z × Phase Γ ↦ J p.1 p.2 i j))
    (hgood : ∀ᵐ z ∂ν, GoodFibre π r H K σ (w z) (J z))
    (T : (Fin k → Circle) → Z × Phase Γ) (hT : QuasiMeasurePreserving T μ (ν.prod σ))
    (hsplit : ∀ᵐ z ∂μ, ∀ a, evalMonomial z (.ofAdd a) = w (T z).1 a * wave (π a) (T z).2) :
    ∃ (P : Matrix n n (Polys k)) (q : Polys k), q ≠ 0 ∧
      ∀ᵐ z ∂μ, (P.map (evaluation z) * J (T z).1 (T z).2).trace = evaluation z q := by
  obtain ⟨P,q,hp,hq,hn,h⟩ := matrix_boundary π r hr K H C hH hC hcone
  refine ⟨polyMat hp.toFinset P, poly hq.toFinset q, poly_ne_zero q hq hn, ?_⟩
  have ht : ∀ᵐ p ∂ν.prod σ,
      (laurent π (w p.1) P p.2 * J p.1 p.2).trace = laurent π (w p.1) q p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (trace_measurable π w hw J hJ P hp q hq)).mpr
    filter_upwards [hgood] with z hz
    exact h σ (w z) (J z) hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  filter_upwards [hsplit, hT.ae ht] with z hz he
  rw [eval_laurent_matrix π _ _ z hz P hp, eval_laurent π _ _ z hz q hq]
  exact he

/-- Combined fibrewise implication of Section 5. The finite relation, rational frame,
and dual frame are all conclusions, obtained from the support and convolution data
and the coordinate splitting. Both target actions are expressed after pullback. -/
theorem boundary_subquotient [BorelSpace Circle] [DecidableEq n]
    (π : (Fin k → ℤ) →+ Γ) (r : Γ →+ ℝ) (hr : Function.Injective r)
    (K : (Fin k → ℤ) → Matrix n n ℂ) (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|)
    (μ : Fin k → Measure Circle)
    [∀ j, NullSingletonClass (μ j)] [∀ j, SigmaFinite (μ j)]
    (E : Set (Fin k → Circle)) (hE : 0 < Measure.pi μ E)
    (ν : Measure Z) (σ : Measure (Phase Γ))
    [IsProbabilityMeasure σ] [σ.IsMulLeftInvariant]
    (w : Z → (Fin k → ℤ) → ℂ) (hw : ∀ a, Measurable fun z ↦ w z a)
    (J : Z → Phase Γ → Matrix n n ℂ)
    (hJ : ∀ i j, Measurable (fun p : Z × Phase Γ ↦ J p.1 p.2 i j))
    (hgood : ∀ᵐ z ∂ν, GoodFibre π r H K σ (w z) (J z))
    (T : (Fin k → Circle) → Z × Phase Γ)
    (hT : QuasiMeasurePreserving T ((Measure.pi μ).restrict E) (ν.prod σ))
    (hsplit : ∀ᵐ z ∂(Measure.pi μ).restrict E, ∀ a,
      evalMonomial z (.ofAdd a) = w (T z).1 a * wave (π a) (T z).2)
    (B D : (Matrix n n (Scalars k))ˣ) (b : Scalars k) (hb : b ≠ 0) :
    let s := phaseLaw μ E hE
    letI := s.valuesAlgebra
    let J₀ := s.germs (fun z ↦ J (T z).1 (T z).2)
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
  obtain ⟨P,q,hq,he⟩ := boundary_relation π r hr K H C hH hC hcone
    ((Measure.pi μ).restrict E) ν σ w hw J hJ hgood T hT hsplit
  exact phase_quotient μ E hE P q hq (fun z ↦ J (T z).1 (T z).2) he B D b hb

end IET.QuotientLine

end
