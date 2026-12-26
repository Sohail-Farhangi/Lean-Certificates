module

public import IET.GainsHierarchy
public import IET.HierarchyAffine
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Interpreting the forward coefficient array

The full-lattice array from the hierarchy evaluates to the ordinary
weighted Gram matrix of the numerical prefix sums. Both the twist and
the time character are retained at this step.
-/

@[expose] public section
noncomputable section

namespace IET.Hierarchy

open IET.Boundary IET.Prefix IET.Coefficient
open scoped ComplexConjugate

variable {Γ Δ ι α : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

theorem wave_neg (v : Δ) (χ : Phase Δ) : wave (-v) χ = conj (wave v χ) := by
  have h := congrArg (fun p : C(Phase Δ, ℂ) => p χ)
    (Mixing.dualCharacters_star (Multiplicative.ofAdd v))
  exact h.symm

def twist (θ : Phase Δ) (v : Δ) : ℂ := wave v θ

def phase (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) : Multiplicative Δ →* ℂ where
  toFun a := twist θ a.toAdd * wave (π a.toAdd) χ
  map_one' := by simp [twist, wave_zero]
  map_mul' a b := by
    simp only [twist, toAdd_mul, map_add, wave_add]
    ring

theorem phase_neg (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) (v : Δ) :
    phase π θ χ (.ofAdd (-v)) = conj (phase π θ χ (.ofAdd v)) := by
  change wave (-v) θ * wave (π (-v)) χ = conj (wave v θ * wave (π v) χ)
  rw [wave_neg, map_neg, wave_neg, map_mul]

def evaluate (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) : Laurent Δ →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ Δ (phase π θ χ)

theorem evaluate_adjoint (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) (p : Laurent Δ) :
    evaluate π θ χ (adjointSeries p) = conj (evaluate π θ χ p) := by
  have aux (x : Δ →₀ ℂ) : evaluate π θ χ (adjointSeries (AddMonoidAlgebra.ofCoeff x)) =
      conj (evaluate π θ χ (AddMonoidAlgebra.ofCoeff x)) := by
    induction x using Finsupp.induction_linear with
    | zero => simp [adjointSeries]
    | add x y hx hy =>
      have ha (a b : Laurent Δ) :
          adjointSeries (a + b) = adjointSeries a + adjointSeries b := by
        rw [adjointSeries, AddMonoidAlgebra.map_add, AddMonoidAlgebra.mapDomain_add]
        rfl
      rw [AddMonoidAlgebra.ofCoeff_add, ha, map_add, map_add, map_add, hx, hy]
    | single v c =>
      change evaluate π θ χ (adjointSeries (AddMonoidAlgebra.single v c)) =
        conj (evaluate π θ χ (AddMonoidAlgebra.single v c))
      simp [adjointSeries, evaluate, smul_eq_mul]
      left
      simpa only [ofAdd_neg, map_inv] using phase_neg π θ χ v
  exact aux p.coeff

variable [DecidableEq ι]

theorem evaluate_polynomial (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) (g : ι → Δ)
    (A : ι → List ι) (k i : ι) :
    evaluate π θ χ (polynomial g A k i) =
      matrix g (fun v => phase π θ χ (.ofAdd v)) A k i := by
  rw [polynomial_evaluation, evaluate, AddMonoidAlgebra.lift_apply', Finsupp.sum]
  symm
  change _ = ∑ v ∈ (polynomial g A k i).coeff.support,
    (polynomial g A k i).coeff v * phase π θ χ (.ofAdd v)
  apply finsum_eq_sum_of_support_subset
  intro v hv
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact left_ne_zero_of_mul hv

variable [Fintype ι]

/-- Rows are parents and columns are children. In entry (i,j), the
coefficient of a pair is the width of its parent. -/
def gram (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) (g : ι → Δ)
    (A : ι → List ι) (p : ι → ℝ) : Matrix ι ι ℂ :=
  let B := matrix g (fun v => phase π θ χ (.ofAdd v)) A
  Matrix.of fun i j => ∑ k, (p k : ℂ) * (conj (B k i) * B k j)

theorem evaluate_forward (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) (g : ι → Δ)
    (A : ι → List ι) (p : ι → ℝ) (i j : ι) :
    evaluate π θ χ (forward g A (fun k => (p k : ℂ)) i j) = gram π θ χ g A p i j := by
  simp only [forward, Matrix.of_apply, map_sum, map_smul, smul_eq_mul, map_mul,
    evaluate_adjoint, evaluate_polynomial, gram]

theorem laurent_approximant (π : (α → ℤ) →+ Γ) (θ : Phase (α → ℤ)) (χ : Phase Γ)
    (g : ι → α → ℤ) (f : ℕ → ι → List ι) (p : ℕ → ι → ℝ) (n : ℕ) :
    laurent π (twist θ) (approximant g f p n) χ =
      gram π θ χ g (towerWords f n) (p n) := by
  let F := forward g (towerWords f n) (fun k => (p n k : ℂ))
  let S := (approximant_finite g f p n).toFinset
  have he : laurent π (twist θ) (approximant g f p n) χ =
      ∑ v ∈ S, (twist θ v * wave (π v) χ) • approximant g f p n v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    apply (approximant_finite g f p n).mem_toFinset.mpr
    intro hz
    apply hv
    change approximant g f p n v = 0 at hz
    simp [hz]
  rw [he]
  apply Matrix.ext
  intro i j
  have hsub : (F i j).coeff.support ⊆ S := by
    intro v hv
    apply (approximant_finite g f p n).mem_toFinset.mpr
    intro hz
    exact (Finsupp.mem_support_iff.mp hv) (congrArg (fun A : Matrix ι ι ℂ => A i j) hz)
  rw [← evaluate_forward, evaluate, AddMonoidAlgebra.lift_apply',
    Finsupp.sum_of_support_subset _ hsub _ (by simp), Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro v _
  change (twist θ v * wave (π v) χ) * (F i j).coeff v =
    (F i j).coeff v * (twist θ v * wave (π v) χ)
  exact mul_comm _ _

end IET.Hierarchy

end
