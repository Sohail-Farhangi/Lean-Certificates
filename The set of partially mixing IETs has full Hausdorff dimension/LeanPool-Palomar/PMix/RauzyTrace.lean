module

public import PMix.RauzyReturn

/-!
# Concatenating first returns along nested sections

An excursion records a finite orbit segment, all its visited labels, and
avoidance of the target section at strictly intermediate times. Its ends
are not constrained to lie in the section. This makes the predicate
stable under deleting a prefix and allows composition by word induction.
-/

@[expose] public section
noncomputable section

namespace PMix.Rauzy

variable {α : Type*}

/-- Positions k = 0,...,|w|−1 have the indicated labels. The final point
is v. No point at indices 1,...,|w|−1 belongs to B. -/
structure Excursion (T : ℝ → ℝ) (P : α → Set ℝ) (B : Set ℝ)
    (t : ℝ) (w : List α) (v : ℝ) : Prop where
  arrival : T^[w.length] t = v
  labels : ∀ k (hk : k < w.length), T^[k] t ∈ P w[k]
  skip : ∀ k : ℕ, 0 < k → k < w.length → T^[k] t ∉ B

namespace Excursion

variable {T S : ℝ → ℝ} {P Q : α → Set ℝ} {B C : Set ℝ}
  {t u v : ℝ} {w z : List α} {i : α}

theorem nil (T : ℝ → ℝ) (P : α → Set ℝ) (B : Set ℝ) (t : ℝ) :
    Excursion T P B t [] t :=
  ⟨rfl,fun k h ↦ (Nat.not_lt_zero k h).elim,fun k _ h ↦ (Nat.not_lt_zero k h).elim⟩

theorem head (h : Excursion T P B t (i :: w) v) : t ∈ P i := h.labels 0 (Nat.zero_lt_succ _)

theorem tail (h : Excursion T P B t (i :: w) v) : Excursion T P B (T t) w v := by
  refine ⟨h.arrival,fun k hk ↦ ?_,fun k _ hk ↦ ?_⟩
  · exact h.labels (k+1) (Nat.succ_lt_succ hk)
  · exact h.skip (k+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk)

theorem append (h : Excursion T P B t w u) (g : Excursion T P C u z v)
    (hCB : C ⊆ B) (hu : 0 < z.length → u ∉ C) : Excursion T P C t (w ++ z) v := by
  have he (k : ℕ) (hk : w.length ≤ k) : T^[k] t = T^[k - w.length] u := by
    rw [← h.arrival, ← Function.iterate_add_apply, Nat.sub_add_cancel hk]
  constructor
  · rw [List.length_append, Nat.add_comm, Function.iterate_add_apply, h.arrival, g.arrival]
  · intro k hk
    rcases lt_or_ge k w.length with hl|hr
    · rw [List.getElem_append_left hl]
      exact h.labels k hl
    · rw [List.getElem_append_right hr, he k hr]
      rw [List.length_append] at hk
      exact g.labels _ (by omega)
  · intro k hpos hk
    rw [List.length_append] at hk
    rcases lt_trichotomy k w.length with hl|hm|hr
    · exact fun hh ↦ h.skip k hpos hl (hCB hh)
    · rw [hm,h.arrival]
      exact hu (by omega)
    · rw [he k hr.le]
      exact g.skip _ (by omega) (by omega)

/-- A path for the first return on B lifts to a path for the original map,
with each letter replaced by its excursion through the older partition.
We require only the inclusion C ⊆ B, not an invariant measure. -/
theorem expand (h : Excursion S Q C t w v) (hCB : C ⊆ B)
    {f : α → List α} (hs : ∀ i t, t ∈ Q i → Excursion T P B t (f i) (S t)) :
    Excursion T P C t (w.flatMap f) v := by
  induction w generalizing t with
  | nil =>
    have he : t = v := h.arrival
    subst v
    exact nil ..
  | cons i w ih =>
    rw [List.flatMap_cons]
    refine (hs i t h.head).append (ih h.tail) hCB fun hlen ↦ ?_
    have hn : 0 < w.length := by
      cases w with
      | nil => simp at hlen
      | cons => exact Nat.zero_lt_succ _
    exact h.skip 1 (by decide) (Nat.succ_lt_succ hn)

theorem firstReturn (h : Excursion T P B t w v)
    (ht : t ∈ B) (hv : v ∈ B) (hw : 0 < w.length) : FirstReturn T B t w.length v :=
  ⟨ht,hw,h.arrival,hv,h.skip⟩

/-- An observable constant on the partition elements can be summed either
on the actual orbit or on the symbolic word. -/
theorem sum {β : Type*} [AddCommMonoid β] (h : Excursion T P B t w v)
    (F : ℝ → β) (f : α → β) (hf : ∀ i t, t ∈ P i → F t = f i) :
    (∑ k ∈ Finset.range w.length, F (T^[k] t)) = (w.map f).sum := by
  induction w generalizing t with
  | nil => simp
  | cons i w ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [ih h.tail, hf i t h.head, add_comm]

end Excursion

end PMix.Rauzy
