module

public import NilBohr.NilSystems
public import NilBohr.TriangularReturns

/-!
# A geometric reduction of the nilrotation return theorem

The arithmetic input is proved for polynomial matrix orbits. We now give a
sufficient condition for a nilsystem to be covered by that proof. A positive
power is allowed so that a finite component group causes no arithmetic
difficulty. One concrete way to supply the condition is a continuous matrix
representation for which the inverse image of the integer subgroup is the
given lattice. No existence theorem for such representations is assumed
as an axiom.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems

open Arithmetic TriangularReturns PolynomialRounding SizeFunction WeightedInverse
open Filter TopologicalReturnTimes ProLimits
open scoped Topology

/-- A rational frequency forces divisibility inside the arithmetic filter. -/
theorem eventually_dvd {q : ℕ} (hq : 0 < q) : ∀ᶠ d in arithmeticFilter, q ∣ d := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have h := (special_residual (.atom (q : ℝ)⁻¹ 1 (by decide))).const_mul (q : ℝ)
  rw [mul_zero] at h
  filter_upwards [(Metric.tendsto_nhds.mp h) 1 one_pos] with d hd
  let z := round ((q : ℝ)⁻¹ * d)
  have he : |(d : ℝ) - q * (z : ℝ)| < 1 := by
    simpa only [SpecialGP.eval, pow_one, Real.dist_eq, sub_zero, mul_sub,
      ← mul_assoc, mul_inv_cancel₀ hq'.ne', one_mul, z] using hd
  have hint : IsIntegralReal ((d : ℝ) - q * (z : ℝ)) :=
    ⟨(d : ℤ) - (q : ℤ) * z, by push_cast; rfl⟩
  have heq := sub_eq_zero.mp (hint.eq_zero_of_abs_lt_one he)
  exact Int.natCast_dvd_natCast.mp ⟨z, by exact_mod_cast heq⟩

/-- Dividing an arithmetic return by q preserves convergence to zero in
the arithmetic filter. The times in question are eventually multiples of q. -/
theorem tendsto_div {q : ℕ} (hq : 0 < q) :
    Tendsto (fun d => d / q) arithmeticFilter arithmeticFilter := by
  intro U hU
  obtain ⟨m, hm, P, ε, hε, hsub⟩ := mem_arithmeticFilter.mp hU
  let Q := fun i => (P i).dilateInput (q : ℝ)⁻¹
  have hQ : specialNeighborhood Q ε ∈ arithmeticFilter :=
    mem_arithmeticFilter.mpr ⟨_, hm, Q, ε, hε, fun _ h => h⟩
  change {d | d / q ∈ U} ∈ arithmeticFilter
  filter_upwards [eventually_dvd hq, hQ] with d hd hdQ
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hq]
  apply hsub
  refine ⟨pos_of_mul_pos_right hdQ.1 (Nat.zero_le _), fun i => ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simpa only [Q, SpecialGP.eval_dilateInput, Nat.cast_mul, inv_mul_cancel_left₀ hq'] using
    hdQ.2 i

/-- A fixed positive power of a system suffices to obtain the original
arithmetic return-neighborhood conclusion. -/
theorem tendsto_of_subsequence {X : Type*} [TopologicalSpace X] {x : X}
    {a : ℕ → X} {q : ℕ} (hq : 0 < q)
    (h : Tendsto (fun d => a (q*d)) arithmeticFilter (𝓝 x)) :
    Tendsto a arithmeticFilter (𝓝 x) := by
  apply (h.comp (tendsto_div hq)).congr'
  filter_upwards [eventually_dvd hq] with d hd
  exact congrArg a (Nat.mul_div_cancel' hd)

/-- At the identity, the size function vanishes. -/
theorem size_one (n : ℕ) : size (1 : Mat n) = 0 := by
  apply le_antisymm _ (size_nonneg _)
  apply (size_le _ (latticeOne n)).trans
  simp only [latticeOne, one_mul, energy]
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i < j
  · simp [h, h.ne]
  · simp [h]

/-- Vanishing of size detects an integral unitriangular matrix. -/
theorem integral_of_size_zero {n : ℕ} {A : Mat n} (hu : UnitUpper A) (hz : size A = 0) :
    IntegralMatrix A := by
  obtain ⟨C, hc⟩ := exists_minimizer _ hu
  have hv := unitUpper_mul _ _ hu C.property.1
  have he : A * C.val = 1 := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · have hsq := entry_sq_le_energy (A * C.val) i j h
      rw [← hc, hz] at hsq
      rw [Matrix.one_apply, ite_eq_right h.ne]
      nlinarith
    · simpa only [Matrix.one_apply, ite_true] using hv.2 i
    · simpa only [Matrix.one_apply, ite_eq_right h.ne'] using hv.1 i j h
  obtain ⟨D, _, hi, hD⟩ := integral_unitUpper_rightInverse _ C.property.1 C.property.2
  rwa [show A = D by calc
    A = A * (C.val * D) := by rw [hD, mul_one]
    _ = D := by rw [← mul_assoc, he, one_mul]]

/-- A local real coordinate statistic on a compact system, evaluated from
a polynomial unitriangular lift of a subsequence of the orbit. -/
def HasPolynomialCoordinates {X : Type} [TopologicalSpace X] (T : X → X) (x : X) : Prop :=
  ∃ (q n : ℕ) (A : ℕ → Mat n) (F : X → ℝ),
    0 < q ∧ PolynomialEntries A ∧ (∀ d, UnitUpper (A d)) ∧ A 0 = 1 ∧
    Continuous F ∧ (∀ y, F y = 0 → y = x) ∧ ∀ d, F (T^[q*d] x) = size (A d)

/-- Theorem 4.1 for every compact system with the stated orbit coordinates. -/
theorem returns_of_polynomial_coordinates {X : Type} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} {x : X} (h : HasPolynomialCoordinates T x) :
    HasSpecialReturnNeighborhoods T x := by
  obtain ⟨q, n, A, F, hq, hp, hu, h0, hF, hdet, horb⟩ := h
  have ht := tendsto_projection hp hu h0 _ continuous_size
    (fun B _ C => size_mul_lattice B C)
  change Tendsto (fun d => size (A d)) arithmeticFilter (𝓝 (size (1 : Mat n))) at ht
  rw [size_one] at ht
  have hsub : Tendsto (fun d => T^[q*d] x) arithmeticFilter (𝓝 x) := by
    rw [tendsto_nhds]
    intro U hU hx
    have hopen := (hU.isClosed_compl.isCompact.image hF).isClosed.isOpen_compl
    have hm : (0 : ℝ) ∈ (F '' Uᶜ)ᶜ := by
      rintro ⟨y, hy, he⟩
      exact hy ((hdet y he).symm ▸ hx)
    filter_upwards [ht.eventually (hopen.eventually_mem hm)] with d hd
    by_contra ho
    exact hd ⟨_, ho, horb d⟩
  exact hasSpecialReturnNeighborhoods_of_tendsto (tendsto_of_subsequence
    (a := fun d => T^[d] x) hq hsub)

/-- The outstanding geometric representation statement for minimal nilsystems. -/
def CoordinateInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), IsNil X T → ForwardMinimal T →
      ∀ x, HasPolynomialCoordinates T x

theorem theorem41_of_coordinates (h : CoordinateInput) : Theorem41 IsNil := by
  intro X _ _ _ _ T hK hT x
  exact returns_of_polynomial_coordinates (h X T hK hT x)

/-- A real matrix representation in which integrality detects precisely the
lattice. Injectivity on the group is not required. -/
structure IntegralRepresentation (M : Nilrotation) where
  dim : ℕ
  ρ : M.G →* Mat dim
  cont : Continuous ρ
  upper : ∀ g, UnitUpper (ρ g)
  lattice : ∀ g, IntegralMatrix (ρ g) ↔ g ∈ M.Γ

namespace IntegralRepresentation

variable {M : Nilrotation} (R : IntegralRepresentation M)

/-- Descend a matrix size statistic for the displacement from a basepoint
to a continuous real function on the coset space. -/
theorem quotient_coordinate (a : M.G) :
    ∃ F : (M.G ⧸ M.Γ) → ℝ, Continuous F ∧ (∀ y, F y = 0 → y = (a : M.G ⧸ M.Γ)) ∧
      ∀ b : M.G, F (b : M.G ⧸ M.Γ) = size (R.ρ (a⁻¹ * b)) := by
  let f : M.G → ℝ := fun b => size (R.ρ (a⁻¹ * b))
  have hc : Continuous (fun b => R.ρ (a⁻¹ * b)) := by
    simp only [map_mul]
    exact continuous_const.mul R.cont
  have hf : Continuous f := continuous_size_comp _ hc (fun _ => R.upper _)
  have he : ∀ b c : M.G, QuotientGroup.leftRel M.Γ b c → f b = f c := by
    intro b c hbc
    let L : Lattice R.dim := ⟨R.ρ (b⁻¹ * c), R.upper _,
      (R.lattice _).mpr (QuotientGroup.leftRel_apply.mp hbc)⟩
    have hmul : R.ρ (a⁻¹ * c) = R.ρ (a⁻¹ * b) * L.val := by
      change _ = _ * R.ρ (b⁻¹ * c)
      rw [← map_mul, mul_assoc, mul_inv_cancel_left]
    unfold f
    rw [hmul, size_mul_lattice]
  let F : (M.G ⧸ M.Γ) → ℝ := fun y => Quotient.liftOn' y f he
  refine ⟨F, hf.quotient_liftOn' he, ?_, fun _ => rfl⟩
  intro y hy
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  exact (QuotientGroup.eq.mpr ((R.lattice (a⁻¹ * b)).mp
    (integral_of_size_zero (R.upper _) hy))).symm

include R in
/-- A lattice-detecting representation supplies the polynomial orbit
coordinates at every basepoint, with q = 1. -/
theorem coordinates {X : Type} [TopologicalSpace X] (T : X → X)
    (e : X ≃ₜ (M.G ⧸ M.Γ)) (he : ∀ x, e (T x) = M.g • e x) (x : X) :
    HasPolynomialCoordinates T x := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e x)
  obtain ⟨F, hF, hdet, hf⟩ := R.quotient_coordinate a
  let A : ℕ → Mat R.dim := fun d => R.ρ (a⁻¹ * (M.g ^ d * a))
  have hA : A = (fun d => R.ρ a⁻¹ * ((R.ρ M.g) ^ d * R.ρ a)) := by
    funext d
    simp only [A, map_mul, map_pow]
  have hp : PolynomialEntries A := by
    rw [hA]
    exact (polynomialEntries_const _).mul
      ((polynomialEntries_pow _ (R.upper _)).mul (polynomialEntries_const _))
  refine ⟨1, R.dim, A, F ∘ e, one_pos, hp, fun _ => R.upper _,
    by simp only [A, pow_zero, one_mul, inv_mul_cancel, map_one], hF.comp e.continuous, ?_, ?_⟩
  · exact fun y hy => e.injective ((hdet _ hy).trans ha)
  · have horbit (d : ℕ) : e (T^[d] x) = ((M.g ^ d * a : M.G) : M.G ⧸ M.Γ) := by
      induction d with
      | zero => simpa using ha.symm
      | succ d ih =>
        rw [Function.iterate_succ_apply', he, ih, pow_succ', mul_assoc]
        rfl
    intro d
    rw [Function.comp_apply, one_mul, horbit, hf]

include R in
/-- Theorem 4.1 for every quotient admitting a lattice-detecting representation. -/
theorem returns {X : Type} [TopologicalSpace X] [CompactSpace X] (T : X → X)
    (e : X ≃ₜ (M.G ⧸ M.Γ)) (he : ∀ x, e (T x) = M.g • e x) (x : X) :
    HasSpecialReturnNeighborhoods T x :=
  returns_of_polynomial_coordinates (R.coordinates T e he x)

end IntegralRepresentation

end NilBohr.NilSystems
