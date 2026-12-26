module

public import IET.Gains

/-!
# Products in the full Laurent algebra

Polynomial identities are proved before evaluating characters. The prefix
formula for a long product therefore holds on the whole lattice, not
merely after restricting numerical phases to a particular fibre.
-/

@[expose] public section
noncomputable section

namespace IET.Prefix

open IET.Coefficient AddMonoidAlgebra Finset

variable {ι κ η Δ Γ : Type*} [AddCommGroup Δ] [AddCommGroup Γ] [DecidableEq ι]

theorem series_append (g : ι → Δ) (u w : List ι) (b : Δ) (i : ι) :
    series g (u ++ w) b i = series g u b i + series g w (b + gain g u) i := by
  induction u generalizing b with
  | nil => simp [gain, series, starts]
  | cons a u ih =>
    rw [List.cons_append, series_cons, series_cons, ih, add_assoc]
    simp [gain, add_assoc]

theorem series_shift (g : ι → Δ) (w : List ι) (t b : Δ) (i : ι) :
    series g w (t+b) i = single t (1 : ℂ) * series g w b i := by
  induction w generalizing b with
  | nil => simp [series, starts]
  | cons a w ih =>
    rw [series_cons, series_cons, add_assoc, ih, mul_add]
    by_cases h : a = i <;> simp [h]

theorem series_transport (g : ι → Δ) (D : Δ →+ Γ) (w : List ι) (b : Δ) (i : ι) :
    series (D ∘ g) w (D b) i = AddMonoidAlgebra.mapDomain D (series g w b i) := by
  induction w generalizing b with
  | nil => simp [series, starts]
  | cons a w ih =>
    rw [series_cons, series_cons, Function.comp_apply, ← map_add, ih, mapDomain_add]
    by_cases h : a = i <;> simp [h]

section TwoAlphabets

variable [DecidableEq κ] [Fintype κ]

theorem series_flatMap (g : ι → Δ) (f : κ → List ι) (w : List κ) (b : Δ) (i : ι) :
    series g (w.flatMap f) b i =
      ∑ k, series (fun k => gain g (f k)) w b k * series g (f k) 0 i := by
  induction w generalizing b with
  | nil => simp [series, starts]
  | cons a w ih =>
    have h : series g (f a) b i = single b (1 : ℂ) * series g (f a) 0 i := by
      simpa using series_shift g (f a) b 0 i
    rw [List.flatMap_cons, series_append, h, ih]
    simp only [series_cons, add_mul, sum_add_distrib, ite_mul, zero_mul]
    simp

theorem polynomial_substitution (g : ι → Δ) (f : κ → List ι) (F : η → List κ) :
    polynomial g (fun a => (F a).flatMap f) =
      polynomial (fun k => gain g (f k)) F * polynomial g f := by
  apply Matrix.ext
  intro a i
  rw [Matrix.mul_apply]
  exact series_flatMap g f (F a) 0 i

/-- The outer matrix is first transported by the monomial substitution D. -/
theorem polynomial_transported (g : ι → Δ) (g' : κ → Γ) (D : Γ →+ Δ)
    (f : κ → List ι) (hD : ∀ k, D (g' k) = gain g (f k)) (F : η → List κ) :
    polynomial g (fun a => (F a).flatMap f) =
      (polynomial g' F).map (AddMonoidAlgebra.mapDomain D) * polynomial g f := by
  have he : (fun k => gain g (f k)) = D ∘ g' := funext fun k => (hD k).symm
  rw [polynomial_substitution g f F, he]
  congr 1
  apply Matrix.ext
  intro a k
  simpa only [polynomial, Matrix.of_apply, Matrix.map_apply, map_zero] using
    series_transport g' D (F a) 0 k

end TwoAlphabets

/-- The words of the level n letters in the original alphabet. -/
def towerWords (f : ℕ → ι → List ι) : ℕ → ι → List ι
  | 0, i => [i]
  | n+1, i => (f n i).flatMap (towerWords f n)

variable [Fintype ι]

/-- Multiply the single-level polynomial matrices, transporting all
letter gains to the initial lattice at each step. -/
def longProduct (g : ι → Δ) (f : ℕ → ι → List ι) : ℕ → Matrix ι ι (Laurent Δ)
  | 0 => 1
  | n+1 => polynomial (fun k => gain g (towerWords f n k)) (f n) * longProduct g f n

theorem longProduct_eq (g : ι → Δ) (f : ℕ → ι → List ι) (n : ℕ) :
    longProduct g f n = polynomial g (towerWords f n) := by
  induction n with
  | zero =>
    apply Matrix.ext
    intro k i
    simp [longProduct, towerWords, polynomial, Matrix.one_apply,
      series, starts, AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [longProduct, ih, ← polynomial_substitution]
    rfl

theorem longProduct_zero_one (g : ι → Δ) (π : Δ →+ Γ) (r : Γ →+ ℝ)
    (hg : ∀ a, 0 < r (π (g a))) (f : ℕ → ι → List ι) (n : ℕ) (k i : ι) (v : Δ) :
    (longProduct g f n k i).coeff v ∈ ({0, 1} : Set ℂ) := by
  rw [longProduct_eq]
  exact polynomial_zero_one g π r hg _ k i v

theorem longProduct_menu {Y : Type*} [TopologicalSpace Y]
    (C : Set ℕ) (u : ℕ → Y) (g : ι → Δ) (π : Δ →+ Γ) (r : Γ →+ ℝ)
    (hg : ∀ a, 0 < r (π (g a))) (f : ℕ → ι → List ι) :
    MatrixMenu C u (longProduct g f) := by
  intro k i
  exact Menu.of_finite ((Set.finite_singleton (1 : ℂ)).insert 0)
    (fun n _ v => longProduct_zero_one g π r hg f n k i v)

end IET.Prefix

end
