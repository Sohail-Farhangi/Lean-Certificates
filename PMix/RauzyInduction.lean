module

public import PMix.RauzyWords
public import PMix.RauzyTrace

/-!
# Return towers for every finite Rauzy walk (§2)

Starting with a valid labelled order and a physical width sequence
realizing the prescribed winners, the induced map on the final interval is
the final labelled exchange. For every point of a given final source
interval the complete itinerary is the same word, the first-return time
is its length, and the column of the matrix product counts the old labels.
The proof composes actual return segments, without dropping endpoints or
requiring ergodicity, normalization or an infinite induction.
-/

@[expose] public section
noncomputable section

open Set
namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] [Fintype α] {p q : Rows α} {e : Arrow α}
  {l : List (Arrow α)} {x y : α → ℝ} {t : ℝ} {i : α}

theorem Step.base_subset (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y) :
    base y ⊆ base x := by
  unfold base
  exact Ico_subset_Ico le_rfl (by rw [(h.cuts hp hw).length]; exact le_add_of_nonneg_right (hw.1 _).le)

theorem Walk.base_subset (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y) :
    base y ⊆ base x := by
  induction h generalizing x with
  | nil => rw [hw.2]
  | cons he _ ih =>
    obtain ⟨z,hz,ht⟩ := hw
    exact (ih (he.valid hp) ht).trans (he.base_subset hp hz)

theorem Step.excursion (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (ht : t ∈ piece q.top y i) :
    Excursion (p.iet x) (piece p.top x) (base y) t (e.word i) (q.iet y t) := by
  obtain ⟨⟨_,_,ha,_,hs⟩,hl⟩ := h.tower hp hw ht
  constructor
  · rw [Arrow.word_length,ha]
  · intro k hk
    rw [Arrow.word_get]
    exact hl k (by rwa [Arrow.word_length] at hk)
  · rw [Arrow.word_length]
    exact hs

/-- The main composition step: induction on the *first* arrow converts
the entire later itinerary into its word in the original labels. -/
theorem Walk.excursion (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (ht : t ∈ piece q.top y i) :
    Excursion (p.iet x) (piece p.top x) (base y) t (itinerary l i) (q.iet y t) := by
  induction h generalizing x with
  | nil =>
    rw [hw.2,itinerary]
    refine ⟨rfl,?_,?_⟩
    · intro k hk
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
      exact ht
    · intro k hk hk'
      exact (Nat.not_lt_of_ge hk hk').elim
  | cons he htail ih =>
    obtain ⟨z,hz,hrest⟩ := hw
    rw [itinerary]
    exact (ih (he.valid hp) hrest ht).expand (htail.base_subset (he.valid hp) hrest)
      (fun _ _ hm ↦ he.excursion hp hz hm)

theorem Walk.tower (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (ht : t ∈ piece q.top y i) :
    FirstReturn (p.iet x) (base y) t (itinerary l i).length (q.iet y t) ∧
    ∀ k (hk : k < (itinerary l i).length),
      (p.iet x)^[k] t ∈ piece p.top x (itinerary l i)[k] := by
  have hq := h.valid hp
  have hy := (h.width_iff.mp hw).1
  have ht₀ := piece_subset_base hq.1 (fun j ↦ (hq.2.2 j).1) hy i ht
  have he := h.excursion hp hw ht
  exact ⟨he.firstReturn ht₀ (hq.iet_mem hy ht) (itinerary_pos _ _), he.labels⟩

theorem Walk.first_return (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (ht : t ∈ base y) :
    ∃ n : ℕ, FirstReturn (p.iet x) (base y) t n (q.iet y t) := by
  obtain ⟨i,hi⟩ := (h.valid hp).top_cover ht
  exact ⟨_, (h.tower hp hw hi).1⟩

/-- One entry of the incidence matrix of the actual induced transformation. -/
theorem Walk.visit_count (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (ht : t ∈ piece q.top y i) (j : α) :
    (∑ k ∈ Finset.range (itinerary l i).length,
      (piece p.top x j).indicator (fun _ ↦ (1 : ℤ)) ((p.iet x)^[k] t)) =
      product ℤ l j i := by
  rw [← itinerary_visits]
  apply (h.excursion hp hw ht).sum
  intro a u hu
  by_cases he : a = j
  · subst a
    rw [indicator_of_mem hu, ite_eq_left rfl]
  · rw [ite_eq_right he, indicator_of_notMem]
    exact fun hj ↦ he (piece_unique hw.positive hu hj (hp.2.2 _).1 (hp.2.2 _).1)

/-- Pointwise return time, computed as the sum of a matrix column. -/
theorem Walk.first_return_column (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (ht : t ∈ piece q.top y i) :
    FirstReturn (p.iet x) (base y) t (∑ j, product ℤ l j i).toNat (q.iet y t) := by
  rw [← itinerary_height,Int.toNat_natCast]
  exact (h.tower hp hw ht).1

end PMix.Rauzy
