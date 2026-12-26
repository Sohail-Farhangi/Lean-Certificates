module

public import IET.BoundaryCone
public import IET.BoundaryExpansion
public import IET.CoefficientMenu

/-!
# Laurent matrices for prefix gains

The full lattice may have a nontrivial kernel for the time functional.
The ordered list of starts is used without choosing representatives of
the time quotient. This gives the coefficient bound required by the
finite-menu argument.
-/

@[expose] public section
noncomputable section

namespace IET.Prefix

open IET.Coefficient AddMonoidAlgebra

variable {ι κ Δ Γ : Type*} [AddCommGroup Δ] [AddCommGroup Γ] [DecidableEq ι]

/-- Polynomial of starts of a chosen letter, with an initial gain b. -/
def series (g : ι → Δ) (w : List ι) (b : Δ) (i : ι) : Laurent Δ :=
  ((starts g w b).map fun x => if x.1 = i then single x.2 (1 : ℂ) else 0).sum

theorem series_cons (g : ι → Δ) (a : ι) (w : List ι) (b : Δ) (i : ι) :
    series g (a::w) b i =
      (if a = i then single b (1 : ℂ) else 0) + series g w (b + g a) i := by
  simp [series, starts]

theorem series_coeff [DecidableEq Δ] (g : ι → Δ) (w : List ι) (b : Δ) (i : ι) (v : Δ) :
    (series g w b i).coeff v = ((starts g w b).count (i,v) : ℂ) := by
  induction w generalizing b with
  | nil => simp [series, starts]
  | cons a w ih =>
    rw [series_cons, coeff_add, Finsupp.add_apply, ih, starts, List.count_cons]
    by_cases ha : a = i <;> by_cases hb : b = v <;>
      simp [ha, hb, add_comm]

/-- The polynomial matrix before evaluating a character. -/
def polynomial (g : ι → Δ) (f : κ → List ι) : Matrix κ ι (Laurent Δ) :=
  Matrix.of fun k i => series g (f k) 0 i

theorem polynomial_coeff_mem (g : ι → Δ) (f : κ → List ι) (k : κ) (i : ι) (v : Δ) :
    (polynomial g f k i).coeff v ≠ 0 ↔ (i,v) ∈ starts g (f k) 0 := by
  classical
  simp [polynomial, series_coeff, List.count_eq_zero]

theorem polynomial_zero_one (g : ι → Δ) (π : Δ →+ Γ) (r : Γ →+ ℝ)
    (hg : ∀ a, 0 < r (π (g a))) (f : κ → List ι) (k : κ) (i : ι) (v : Δ) :
    (polynomial g f k i).coeff v ∈ ({0, 1} : Set ℂ) := by
  classical
  rcases coeff_zero_one g π r hg (f k) i v with h | h <;>
    simp [polynomial, series_coeff, h]

theorem polynomial_menu {Y : Type*} [TopologicalSpace Y]
    (C : Set ℕ) (u : ℕ → Y) (g : ι → Δ) (π : Δ →+ Γ) (r : Γ →+ ℝ)
    (hg : ∀ a, 0 < r (π (g a))) (f : ℕ → κ → List ι) :
    MatrixMenu C u (fun n => polynomial g (f n)) := by
  intro k i
  exact Menu.of_finite ((Set.finite_singleton (1 : ℂ)).insert 0)
    (fun n _ v => polynomial_zero_one g π r hg (f n) k i v)

/-- Recover the numerical prefix matrix from the Laurent coefficients. -/
theorem polynomial_evaluation (g : ι → Δ) (f : κ → List ι) (θ : Δ → ℂ) (k : κ) (i : ι) :
    matrix g θ f k i = ∑ᶠ v, (polynomial g f k i).coeff v * θ v := by
  classical
  simp only [matrix, Matrix.of_apply, polynomial, series_coeff]
  exact row_expansion _ _ _ _

/-- Laurent adjoint: conjugate coefficients and reverse the exponents. -/
def adjointSeries (p : Laurent Δ) : Laurent Δ :=
  AddMonoidAlgebra.mapDomain Neg.neg (AddMonoidAlgebra.map (starRingEnd ℂ).toAddMonoidHom p)

theorem adjointSeries_coeff (p : Laurent Δ) (v : Δ) :
    (adjointSeries p).coeff v = starRingEnd ℂ (p.coeff (-v)) := by
  have h := Finsupp.mapDomain_apply_of_injective (f := (Neg.neg : Δ → Δ))
    neg_injective (AddMonoidAlgebra.map (starRingEnd ℂ).toAddMonoidHom p).coeff (-v)
  rw [neg_neg] at h
  exact h

/-- Any nonzero coefficient of the product is realized by a pair of
starts. This implication requires no positivity of complex weights. -/
theorem pair_witness (g : ι → Δ) (f : κ → List ι) (k l : κ) (i j : ι) (v : Δ)
    (h : (adjointSeries (polynomial g f k i) * polynomial g f l j).coeff v ≠ 0) :
    ∃ x y : Δ, (i,x) ∈ starts g (f k) 0 ∧ (j,y) ∈ starts g (f l) 0 ∧ y - x = v := by
  rw [coeff_mul_apply_left, Finsupp.sum] at h
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [adjointSeries_coeff] at ha
  refine ⟨-a, -a + v, (polynomial_coeff_mem _ _ _ _ _).mp ?_,
    (polynomial_coeff_mem _ _ _ _ _).mp (right_ne_zero_of_mul ha), by abel⟩
  intro hz
  exact ha (by rw [hz, map_zero, zero_mul])

end IET.Prefix

end
