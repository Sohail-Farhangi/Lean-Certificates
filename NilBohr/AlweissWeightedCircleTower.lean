module

public import NilBohr.AlweissTowers
public import NilBohr.NewtonTower

/-!
# Realizing homogeneous dilations on the polynomial circle tower

At the final level, evaluation at zero followed by the size function
descends to the quotient by all integer-valued polynomial matrices.
The number of circles used is bounded by the number of matrix entries
times one plus the largest dilation exponent.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

open PolyGroup SizeFunction PolynomialRounding WeightedMatrices ReverseModels

variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

/-- The observable at the top of the tower, evaluated along the orbit of
the polynomial lift. -/
theorem level_observation (M : Level h) (hM : ∀ A ∈ M.H, IntegerValued A.mat)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : UnitUpper B) :
    ∃ (x : M.Space) (F : M.Space → ℝ), Continuous F ∧
      ∀ d : ℕ, F (M.action^[d] x) = size (dilate a (d : ℝ) B) := by
  let f (A : G h) := size (val A 0)
  have hf : Continuous f := continuous_size_comp _ (continuous_val 0) (fun A => unit_val A 0)
  have hrel : ∀ A C : G h, QuotientGroup.leftRel M.H A C → f A = f C := by
    intro A C hrel
    have hi := hM _ (QuotientGroup.leftRel_apply.mp hrel) 0
    rw [Int.cast_zero] at hi
    let L : Lattice n := ⟨val (A⁻¹ * C) 0, unit_val _ _, hi⟩
    have he : val C 0 = val A 0 * L.val := by
      change val C 0 = val A 0 * val (A⁻¹ * C) 0
      rw [← val_mul, mul_inv_cancel_left]
    unfold f
    rw [he, size_mul_lattice]
  let F (x : M.Space) := Quotient.liftOn' x f hrel
  let P : G h := ⟨polynomialLift a B, lift_unitUpper a B hB, lift_degreeBound a B⟩
  refine ⟨(P : M.Space), F, hf.quotient_liftOn' hrel, ?_⟩
  intro d
  have hs : Function.Semiconj (fun A : G h => (A : M.Space)) shift M.action :=
    fun A => (M.action_mk A).symm
  change F (M.action^[d] ((fun A : G h => (A : M.Space)) P)) = _
  rw [← hs.iterate_right d P]
  change size (val (shift^[d] P) 0) = _
  rw [shift_iterate, add_zero]
  exact congrArg size (lift_eval a B d)

theorem test_card_bound (hn : n ≤ V) (a : Fin n → ℕ) :
    (tests a V).card ≤ V * (V * (V + 1)) := by
  apply (Finset.card_le_univ _).trans
  simp only [Index, Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul hn (Nat.mul_le_mul_right _ hn)

/-- Uniformity holds over all coefficients and all admissible exponent
lists of the indicated dimensions. -/
theorem weighted_circle_tower : TowerModels := by
  intro V
  refine ⟨V * (V * (V + 1)), ?_⟩
  intro n hn a ha hv B hB
  obtain ⟨M, ht, hM⟩ := full_tower ha.monotone hv
  exact ⟨(tests a V).card, M.Space, inferInstance, M.compact, M.hausdorff,
    M.action, test_card_bound hn a, ht, level_observation M hM B hB⟩

end NilBohr.Alweiss
