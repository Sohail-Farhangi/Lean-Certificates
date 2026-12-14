module

public import NilBohr.PolynomialReduction
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Compact orbit closures of polynomial size sequences

A sequence consists of the size at every integer, positive or negative.
The coefficient reduction gives a compact family containing all its shifts,
and each member of this family returns along the arithmetic filter.
-/

@[expose] public section
noncomputable section

namespace NilBohr.SizeSequences

open Filter Polynomial WeightedMatrices PolynomialRounding SizeFunction
open PolynomialReduction TriangularReturns WeightedInverse BoundedStepRounding
open Arithmetic
open scoped Topology

variable {n : ℕ}

abbrev Seq := ℤ → ℝ

def shift : Seq ≃ₜ Seq where
  toFun u z := u (z + 1)
  invFun u z := u (z - 1)
  left_inv u := by ext z; simp
  right_inv u := by ext z; simp
  continuous_toFun := continuous_pi fun z => continuous_apply (z + 1)
  continuous_invFun := continuous_pi fun z => continuous_apply (z - 1)

theorem shift_iterate (u : Seq) (d : ℕ) (z : ℤ) :
    shift^[d] u z = u (z + d) := by
  induction d generalizing z with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    change shift^[d] u (z + 1) = _
    rw [ih]
    congr 1
    omega

def observe (A : PMat n) : Seq := fun z => size (evalMat A z)

/-- A polynomial sequence of size observations at arbitrary basepoint
converges to its initial value along the arithmetic filter. -/
theorem tendsto_size (A : PMat n) (hA : UnitUpper A) :
    Tendsto (fun d : ℕ => size (evalMat A d)) arithmeticFilter (𝓝 (size (evalMat A 0))) := by
  let B := evalMat A 0
  have hu : UnitUpper B := unitUpper_evalMat A hA _
  let I := inverseSeries B
  have hi : UnitUpper I := inverseSeries_unitUpper B hu
  let C : ℕ → Mat n := fun d => I * evalMat A d
  have hp : PolynomialEntries C :=
    (polynomialEntries_const _).mul (fun i j => ⟨A i j, fun _ => rfl⟩)
  have hc (d : ℕ) : UnitUpper (C d) := unitUpper_mul _ _ hi (unitUpper_evalMat A hA _)
  have h0 : C 0 = 1 := by
    simp only [C, Nat.cast_zero]
    exact inverseSeries_mul _ hu
  let q : Unitriangular n → ℝ := fun x => size (B * x.val)
  have hq : Continuous q := continuous_size_comp _
    (continuous_const.mul continuous_subtype_val) (fun x => unitUpper_mul _ _ hu x.property)
  have hl : ∀ (D : Mat n) (hD : UnitUpper D) (L : Lattice n),
      q ⟨D * L.val, unitUpper_mul _ _ hD L.property.1⟩ = q ⟨D, hD⟩ := by
    intro D hD L
    change size (B * (D * L.val)) = size (B * D)
    rw [← mul_assoc, size_mul_lattice]
  have h := tendsto_projection hp hc h0 q hq hl
  have he : B * I = 1 := mul_inverseSeries B hu
  simpa only [q, C, ← mul_assoc, he, one_mul, mul_one] using h

/-- Simultaneous convergence at every coordinate gives recurrence of the
whole sequence in the product topology. -/
theorem tendsto_observe (A : PMat n) (hA : UnitUpper A) :
    Tendsto (fun d : ℕ => shift^[d] (observe A)) arithmeticFilter (𝓝 (observe A)) := by
  apply tendsto_pi_nhds.mpr
  intro z
  simpa only [observe, shift_iterate, Int.cast_add, Int.cast_natCast, evalMat_affine, one_mul,
    add_zero] using tendsto_size _ (unitUpper_affine A hA (z : ℝ) 1)

/-- Independent coefficients for all strict upper entries. Neither the
diagonal nor the zero entries below it are stored. -/
abbrev Coeffs (n D : ℕ) := Fin n → Fin n → Fin (D + 1) → ℝ

def make {D : ℕ} (c : Coeffs n D) : PMat n :=
  fun i j => if i < j then coefficientPolynomial D (c i j) else (1 : PMat n) i j

theorem make_unitUpper {D : ℕ} (c : Coeffs n D) : UnitUpper (make c) := by
  constructor
  · intro i j hji
    simp [make, not_lt_of_ge hji.le, hji.ne']
  · intro i
    simp [make]

theorem continuous_observe_make (n D : ℕ) :
    Continuous (fun c : Coeffs n D => observe (make c)) := by
  apply continuous_pi
  intro z
  apply continuous_size_comp (fun c : Coeffs n D => evalMat (make c) z) _
    (fun c => unitUpper_evalMat _ (make_unitUpper c) _)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hij : i < j
  · simp only [evalMat, make, ite_eq_left hij, coefficientPolynomial_eval]
    apply continuous_finsetSum
    intro l _
    have hc : Continuous (fun c : Coeffs n D => c i) := continuous_apply i
    have hd : Continuous (fun c : Coeffs n D => c i j) := (continuous_apply j).comp hc
    have he : Continuous (fun c : Coeffs n D => c i j l) := (continuous_apply l).comp hd
    exact he.mul continuous_const
  · simp only [evalMat, make, ite_eq_right hij]
    exact continuous_const

def family (n D : ℕ) : Set Seq :=
  (fun c : Coeffs n D => observe (make c)) '' Set.Icc 0 1

theorem compact_family (n D : ℕ) : IsCompact (family n D) :=
  isCompact_Icc.image (continuous_observe_make n D)

theorem mem_family (a : Fin n → ℕ) (ha : Monotone a) (D : ℕ) (hD : ∀ j, a j ≤ D)
    (A : PMat n) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    observe A ∈ family n D := by
  classical
  obtain ⟨Q, hQ, hdQ, hbox, he⟩ := PolynomialReduction.normalize a ha A hA hdA
  let c : Coeffs n D := fun i j k => if i < j then (Q i j).coeff k else 0
  have hc (i j : Fin n) (k : Fin (D+1)) : c i j k ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : i < j
    · simpa only [c, ite_eq_left h] using hbox i j h k
    · simp [c, h]
  refine ⟨c, ⟨fun i j k => (hc i j k).1, fun i j k => (hc i j k).2⟩, ?_⟩
  have hmake : make c = Q := by
    apply Matrix.ext
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · have hdeg : (Q i j).natDegree < D + 1 :=
        Nat.lt_succ_of_le ((hdQ i j).trans ((Nat.sub_le _ _).trans (hD j)))
      have hcoe : c i j = Polynomial.toFn (D+1) (Q i j) := by
        funext k
        exact ite_eq_left h
      rw [make, ite_eq_left h, hcoe]
      exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg
    · simp [make, hQ.2 i]
    · simp [make, not_lt_of_ge h.le, hQ.1 i j h, h.ne']
  change observe (make c) = observe A
  rw [hmake]
  exact funext fun z => (he z).symm

/-- Each point of the orbit closure has another polynomial realization.
In particular, it has arbitrarily precise arithmetic return neighborhoods. -/
theorem orbit_closure (a : Fin n → ℕ) (ha : Monotone a) (A : PMat n)
    (hA : UnitUpper A) (hdA : DegreeBound a A) :
    let K := closure (Set.range fun d : ℕ => shift^[d] (observe A))
    IsCompact K ∧ ∀ x ∈ K, Tendsto (fun d : ℕ => shift^[d] x) arithmeticFilter (𝓝 x) := by
  let D := Finset.univ.sup a
  have hD (i : Fin n) : a i ≤ D := Finset.le_sup (f := a) (Finset.mem_univ i)
  have hsub : Set.range (fun d : ℕ => shift^[d] (observe A)) ⊆ family n D := by
    rintro _ ⟨d, rfl⟩
    have he : shift^[d] (observe A) = observe (affine A d 1) := by
      funext z
      simp only [shift_iterate, observe, evalMat_affine, Int.cast_add, Int.cast_natCast, one_mul,
        add_comm (z : ℝ)]
    change shift^[d] (observe A) ∈ family n D
    rw [he]
    exact mem_family a ha D hD _ (unitUpper_affine _ hA _ _) (degreeBound_affine a _ hdA _ _)
  have hc := closure_minimal hsub (compact_family n D).isClosed
  refine ⟨(compact_family n D).of_isClosed_subset isClosed_closure hc, ?_⟩
  intro x hx
  obtain ⟨c, _, rfl⟩ := hc hx
  exact tendsto_observe _ (make_unitUpper c)

end NilBohr.SizeSequences
