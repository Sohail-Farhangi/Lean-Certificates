module

public import IET.GainsProduct

/-!
# Finite counts of pairs of starts

Counting independently in two words allows the four terms in a
concatenation to be separated. The two cross terms are nonnegative;
the internal counts are invariant under translation of the initial gain.
-/

@[expose] public section
noncomputable section

namespace IET.Prefix

open AddMonoidAlgebra

variable {ι Δ Γ : Type*} [AddCommGroup Δ] [AddCommGroup Γ] [DecidableEq ι] [DecidableEq Δ]

/-- For each start of i in the first word, count all matching starts of
j in the second word. Here v is the second gain minus the first. -/
def crossCount (g : ι → Δ) (i j : ι) (v : Δ) (w : List ι) (c : Δ) :
    List ι → Δ → ℕ
  | [], _ => 0
  | a::u, b => (if a = i then (starts g w c).count (j, b + v) else 0) +
      crossCount g i j v w c u (b + g a)

def pairCount (g : ι → Δ) (i j : ι) (v : Δ) (w : List ι) : ℕ :=
  crossCount g i j v w 0 w 0

theorem crossCount_coeff (g : ι → Δ) (i j : ι) (v : Δ) (w : List ι) (c : Δ)
    (u : List ι) (b : Δ) :
    (adjointSeries (series g u b i) * series g w c j).coeff v =
      (crossCount g i j v w c u b : ℂ) := by
  induction u generalizing b with
  | nil => simp [series, starts, adjointSeries, crossCount]
  | cons a u ih =>
    have ha (p q : IET.Coefficient.Laurent Δ) :
        adjointSeries (p + q) = adjointSeries p + adjointSeries q := by
      rw [adjointSeries, AddMonoidAlgebra.map_add, mapDomain_add]
      rfl
    rw [series_cons, ha, add_mul, coeff_add, Finsupp.add_apply, ih, crossCount, Nat.cast_add]
    by_cases h : a = i
    · simp [h, adjointSeries, coeff_single_mul_apply, series_coeff]
    · simp [h, adjointSeries]

omit [DecidableEq ι] [DecidableEq Δ] in
theorem starts_append (g : ι → Δ) (u w : List ι) (b : Δ) :
    starts g (u ++ w) b = starts g u b ++ starts g w (b + gain g u) := by
  induction u generalizing b with
  | nil => simp [starts, gain]
  | cons a u ih => simp [starts, ih, gain, add_assoc]

theorem count_shift (g : ι → Δ) (w : List ι) (c t : Δ) (j : ι) (y : Δ) :
    (starts g w (t+c)).count (j,t+y) = (starts g w c).count (j,y) := by
  induction w generalizing c with
  | nil => simp [starts]
  | cons a w ih =>
    simp only [starts, List.count_cons, add_assoc, ih, beq_iff_eq, Prod.mk.injEq,
      add_right_inj]

theorem crossCount_shift (g : ι → Δ) (i j : ι) (v : Δ) (w : List ι) (c : Δ)
    (u : List ι) (b t : Δ) :
    crossCount g i j v w (t+c) u (t+b) = crossCount g i j v w c u b := by
  induction u generalizing b with
  | nil => rfl
  | cons a u ih =>
    rw [crossCount, crossCount, add_assoc, add_assoc t b, count_shift, ih]

theorem crossCount_append_first (g : ι → Δ) (i j : ι) (v : Δ) (w : List ι) (c : Δ)
    (u z : List ι) (b : Δ) :
    crossCount g i j v w c (u ++ z) b =
      crossCount g i j v w c u b + crossCount g i j v w c z (b + gain g u) := by
  induction u generalizing b with
  | nil => simp [crossCount, gain]
  | cons a u ih => simp [crossCount, ih, gain, add_assoc]

theorem crossCount_append_second (g : ι → Δ) (i j : ι) (v : Δ) (w z : List ι)
    (c : Δ) (u : List ι) (b : Δ) :
    crossCount g i j v (w ++ z) c u b =
      crossCount g i j v w c u b + crossCount g i j v z (c + gain g w) u b := by
  induction u generalizing b with
  | nil => rfl
  | cons a u ih =>
    rw [crossCount, crossCount, crossCount, ih, starts_append, List.count_append]
    by_cases h : a = i <;> simp only [h, ite_true, ite_false] <;> omega

/-- Concatenation retains all pairs internal to either word. -/
theorem pairCount_append (g : ι → Δ) (i j : ι) (v : Δ) (u w : List ι) :
    pairCount g i j v u + pairCount g i j v w ≤ pairCount g i j v (u ++ w) := by
  have he : crossCount g i j v w (gain g u) w (gain g u) = pairCount g i j v w := by
    simpa only [add_zero, pairCount] using crossCount_shift g i j v w 0 w 0 (gain g u)
  unfold pairCount at *
  rw [crossCount_append_first, crossCount_append_second, crossCount_append_second,
    zero_add, he]
  omega

/-- Every first start has at most one matching second start; the
projection to the time lattice still separates them. -/
theorem pairCount_le (g : ι → Δ) (π : Δ →+ Γ) (r : Γ →+ ℝ) (hg : ∀ a, 0 < r (π (g a)))
    (i j : ι) (v : Δ) (w : List ι) : pairCount g i j v w ≤ w.count i := by
  have hs := (projected_distinct g π r hg w 0).of_map
  have h (u : List ι) (b : Δ) : crossCount g i j v w 0 u b ≤ u.count i := by
    induction u generalizing b with
    | nil => simp [crossCount]
    | cons a u ih =>
      have hn := List.nodup_iff_count_le_one.mp hs (j, b + v)
      specialize ih (b + g a)
      rw [crossCount, List.count_cons]
      by_cases he : a = i
      · subst a
        simp
        omega
      · simpa [he] using ih
  exact h w 0

end IET.Prefix

end
