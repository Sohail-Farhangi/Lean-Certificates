module

public import PMix.RauzyTower

/-!
# Substitution and visit-count matrices along arbitrary Rauzy paths

A later induction step spells its itinerary in the labels of the preceding
step. To express it in the original labels, expand each of those labels
by the earlier substitution. Thus the first arrow expands last, while
the corresponding matrix multiplies on the left.
-/

@[expose] public section
noncomputable section

namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α]

def Arrow.word (e : Arrow α) (i : α) : List α :=
  (List.range (e.height i)).map (e.label i)

@[simp] theorem Arrow.word_length (e : Arrow α) (i : α) :
    (e.word i).length = e.height i := by simp [Arrow.word]

theorem Arrow.word_pos (e : Arrow α) (i : α) : 0 < (e.word i).length := by
  rw [word_length, height]
  split <;> decide

theorem Arrow.word_get (e : Arrow α) (i : α) (k : ℕ) (hk : k < (e.word i).length) :
    (e.word i)[k] = e.label i k := by simp [Arrow.word]

def itinerary : List (Arrow α) → α → List α
  | [], i => [i]
  | e :: l, i => (itinerary l i).flatMap e.word

theorem itinerary_pos (l : List (Arrow α)) (i : α) : 0 < (itinerary l i).length := by
  induction l with
  | nil => exact Nat.zero_lt_succ _
  | cons e l ih =>
    rw [itinerary]
    cases hw : itinerary l i with
    | nil => simp [hw] at ih
    | cons j w =>
      rw [List.flatMap_cons, List.length_append]
      exact (e.word_pos j).trans_le (Nat.le_add_right _ _)

theorem itinerary_append (l k : List (Arrow α)) (i : α) :
    itinerary (l ++ k) i = (itinerary k i).flatMap (itinerary l) := by
  induction l with
  | nil => simp [show itinerary ([] : List (Arrow α)) = fun j ↦ [j] from rfl]
  | cons e l ih =>
    rw [List.cons_append, itinerary, ih, List.flatMap_assoc]
    rfl

/-- Integer count of a specified letter in a word. -/
def visits (w : List α) (j : α) : ℤ :=
  (w.map fun i ↦ if i = j then (1 : ℤ) else 0).sum

@[simp] theorem visits_nil (j : α) : visits [] j = 0 := rfl

theorem visits_cons (w : List α) (i j : α) :
    visits (i :: w) j = (if i = j then 1 else 0) + visits w j := by simp [visits]

theorem visits_append (w v : List α) (j : α) :
    visits (w ++ v) j = visits w j + visits v j := by simp [visits]

theorem Arrow.word_visits (e : Arrow α) (i j : α) : visits (e.word i) j = e.matrix ℤ j i := by
  rw [← Arrow.label_count, visits, Arrow.word, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

variable [Fintype α]

theorem visits_flatMap (w : List α) (f : α → List α) (j : α) :
    visits (w.flatMap f) j = ∑ i, visits (f i) j * visits w i := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.flatMap_cons, visits_append, ih]
    simp only [visits_cons, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Matrix entry (j,i) counts visits of column i to the original label j. -/
theorem itinerary_visits (l : List (Arrow α)) (i j : α) :
    visits (itinerary l i) j = product ℤ l j i := by
  induction l generalizing j with
  | nil => simp [itinerary, visits, product, Matrix.one_apply, eq_comm]
  | cons e l ih =>
    rw [itinerary, visits_flatMap]
    change _ = (e.matrix ℤ * product ℤ l) j i
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Arrow.word_visits, ih]

theorem visits_sum (w : List α) : ∑ j, visits w j = (w.length : ℤ) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [visits_cons, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ih, List.length_cons, Nat.cast_succ, add_comm]

theorem itinerary_height (l : List (Arrow α)) (i : α) :
    ((itinerary l i).length : ℤ) = ∑ j, product ℤ l j i := by
  rw [← visits_sum]
  exact Finset.sum_congr rfl fun j _ ↦ itinerary_visits l i j

end PMix.Rauzy
