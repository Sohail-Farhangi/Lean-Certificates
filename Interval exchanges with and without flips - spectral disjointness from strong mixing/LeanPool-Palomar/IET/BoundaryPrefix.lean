module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Ring

/-!
# Prefix matrices and substitution
The prefix gains are a list, not a set: all occurrences of the same letter count.
Height positivity is used only when proving that the projected starts are distinct.
-/

@[expose] public section

noncomputable section

namespace IET.Prefix

open Finset

variable {ι κ η Δ Γ : Type*} [AddCommGroup Δ] [AddCommGroup Γ]

/-- Total gain of a word of letters with prescribed gains. -/
def gain (g : ι → Δ) (w : List ι) : Δ := (w.map g).sum

/-- Starts, recording the letter and the gain of the prefix before its occurrence. -/
def starts (g : ι → Δ) : List ι → Δ → List (ι × Δ)
  | [], _ => []
  | a :: w, b => (a,b) :: starts g w (b + g a)

theorem starts_height (g : ι → Δ) (r : Δ →+ ℝ) (hg : ∀ a, 0 < r (g a))
    (w : List ι) (b : Δ) :
    ∀ x ∈ starts g w b, r b ≤ r x.2 ∧ r x.2 < r (b + gain g w) := by
  induction w generalizing b with
  | nil => simp [starts]
  | cons a w ih =>
    have hw : 0 ≤ r (gain g w) := by
      unfold gain
      rw [map_list_sum]
      apply List.sum_nonneg
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y,⟨z,_,rfl⟩,rfl⟩ := hx
      exact (hg z).le
    rw [starts, show gain g (a::w) = g a + gain g w by simp [gain], ← add_assoc]
    intro x hx
    rcases List.mem_cons.mp hx with he|ht
    · subst x
      refine ⟨le_rfl, ?_⟩
      rw [map_add, map_add]
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (hg a)) (le_add_of_nonneg_right hw)
    obtain ⟨hmin,hmax⟩ := ih (b + g a) x ht
    exact ⟨le_trans (by rw [map_add]; exact le_add_of_nonneg_right (hg a).le) hmin, hmax⟩

/-- Strict increase is along the ordered list, even across distinct letters. -/
theorem starts_strict (g : ι → Δ) (r : Δ →+ ℝ) (hg : ∀ a, 0 < r (g a))
    (w : List ι) (b : Δ) :
    (starts g w b).Pairwise (fun x y ↦ r x.2 < r y.2) := by
  induction w generalizing b with
  | nil => simp [starts]
  | cons a w ih =>
    rw [starts, List.pairwise_cons]
    refine ⟨?_, ih _⟩
    intro y hy
    have h := (starts_height g r hg w _ y hy).1
    rw [map_add] at h
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (hg a)) h

theorem projected_distinct (g : ι → Δ) (π : Δ →+ Γ) (r : Γ →+ ℝ)
    (hg : ∀ a, 0 < r (π (g a))) (w : List ι) (b : Δ) :
    ((starts g w b).map fun x ↦ π x.2).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply (starts_strict g (r.comp π) hg w b).imp
  intro x y h he
  exact h.ne (congrArg r he)

theorem coeff_zero_one [DecidableEq ι] [DecidableEq Δ]
    (g : ι → Δ) (π : Δ →+ Γ) (r : Γ →+ ℝ)
    (hg : ∀ a, 0 < r (π (g a))) (w : List ι) (i : ι) (v : Δ) :
    (starts g w 0).count (i,v) = 0 ∨ (starts g w 0).count (i,v) = 1 := by
  have h := (projected_distinct g π r hg w 0).of_map
  have hc := List.nodup_iff_count_le_one.mp h (i,v)
  omega

variable [DecidableEq ι]

/-- One row of prefix sums. The starting gain is kept explicit for concatenation. -/
def row (g : ι → Δ) (θ : Δ → ℂ) (w : List ι) (b : Δ) (i : ι) : ℂ :=
  ((starts g w b).map fun x ↦ if x.1 = i then θ x.2 else 0).sum

theorem row_cons (g : ι → Δ) (θ : Δ → ℂ) (a : ι) (w : List ι) (b : Δ) (i : ι) :
    row g θ (a::w) b i = (if a = i then θ b else 0) + row g θ w (b + g a) i := by
  simp [row, starts]

theorem row_append (g : ι → Δ) (θ : Δ → ℂ) (u w : List ι) (b : Δ) (i : ι) :
    row g θ (u ++ w) b i = row g θ u b i + row g θ w (b + gain g u) i := by
  induction u generalizing b with
  | nil => simp [gain, row, starts]
  | cons a u ih =>
    rw [List.cons_append, row_cons, row_cons, ih, add_assoc]
    simp [gain, add_assoc]

theorem row_shift (g : ι → Δ) (θ : Δ → ℂ) (hθ : ∀ x y, θ (x+y) = θ x * θ y)
    (w : List ι) (t b : Δ) (i : ι) :
    row g θ w (t+b) i = θ t * row g θ w b i := by
  induction w generalizing b with
  | nil => simp [row, starts]
  | cons a w ih =>
    rw [row_cons, row_cons, add_assoc, ih, mul_add, hθ]
    by_cases h : a = i <;> simp [h]

/-- Rows are parents, columns are children. -/
def matrix (g : ι → Δ) (θ : Δ → ℂ) (f : κ → List ι) : Matrix κ ι ℂ :=
  Matrix.of fun k i ↦ row g θ (f k) 0 i

variable [DecidableEq κ] [Fintype κ]

theorem row_flatMap (g : ι → Δ) (θ : Δ → ℂ) (hθ : ∀ x y, θ (x+y) = θ x * θ y)
    (f : κ → List ι) (w : List κ) (b : Δ) (i : ι) :
    row g θ (w.flatMap f) b i =
      ∑ k, row (fun k ↦ gain g (f k)) θ w b k * row g θ (f k) 0 i := by
  induction w generalizing b with
  | nil => simp [row, starts]
  | cons a w ih =>
    have h : row g θ (f a) b i = θ b * row g θ (f a) 0 i := by
      simpa using row_shift g θ hθ (f a) b 0 i
    rw [List.flatMap_cons, row_append, h, ih]
    simp only [row_cons, add_mul, sum_add_distrib, ite_mul, zero_mul]
    simp

/-- Substitution multiplies the matrices in parent-to-child order, with the phase
on a substituted letter evaluated at the total gain of its word. -/
theorem substitution (g : ι → Δ) (θ : Δ → ℂ) (hθ : ∀ x y, θ (x+y) = θ x * θ y)
    (f : κ → List ι) (F : η → List κ) :
    matrix g θ (fun a ↦ (F a).flatMap f) =
      matrix (fun k ↦ gain g (f k)) θ F * matrix g θ f := by
  ext a i
  rw [Matrix.mul_apply]
  exact row_flatMap g θ hθ f (F a) 0 i

/-- Transporting the gains through the lattice map is the same as precomposing
the phase. This uses additivity only, so it also works after passing to a quotient. -/
theorem row_transport (g : ι → Δ) (D : Δ →+ Γ) (θ : Γ → ℂ) (w : List ι) (b : Δ) (i : ι) :
    row (D ∘ g) θ w (D b) i = row g (θ ∘ D) w b i := by
  induction w generalizing b with
  | nil => simp [row, starts]
  | cons a w ih =>
    rw [row_cons, row_cons, Function.comp_apply, ← map_add, ih]
    rfl

/-- Product identity with the second phase written explicitly as the transported phase. -/
theorem transported_substitution (g : ι → Δ) (g' : κ → Γ) (D : Γ →+ Δ)
    (θ : Δ → ℂ) (hθ : ∀ x y, θ (x+y) = θ x * θ y)
    (f : κ → List ι) (hD : ∀ k, D (g' k) = gain g (f k)) (F : η → List κ) :
    matrix g θ (fun a ↦ (F a).flatMap f) =
      matrix g' (θ ∘ D) F * matrix g θ f := by
  have he : (fun k ↦ gain g (f k)) = D ∘ g' := funext fun k ↦ (hD k).symm
  rw [substitution g θ hθ f F, he]
  congr 1
  ext a k
  simpa only [matrix, Matrix.of_apply, map_zero] using row_transport g' D θ (F a) 0 k

end IET.Prefix

end
