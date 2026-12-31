module

public import PMix.Origin
public import PMix.Orders

/-! # Exact cut identities for the change of origin

Splitting the initial interval moves all old noninitial, nonterminal
cuts left by b, in both rows. The inserted label has bottom rank n+2.
The algebra here does not require any comparison of b with the old last width.
-/

@[expose] public section
noncomputable section

namespace PMix.Origin

variable {n : ℕ}

private theorem shifted_sum (x : Fin (n+2) → ℝ) (b : ℝ) (i : Fin (n+1))
    (p : Fin (n+1) → Prop) [DecidablePred p] (hp : p 0 ↔ i ≠ 0) :
    (∑ j, if p j then split x b (small j) else 0) =
    (∑ j, if p j then x j.castSucc else 0) - (if i = 0 then 0 else b) := by
  have h (j : Fin (n+1)) : (if p j then split x b (small j) else 0) =
      (if p j then x j.castSucc else 0) - (if j = 0 then (if p 0 then b else 0) else 0) := by
    by_cases hj : j = 0
    · subst j
      by_cases h0 : p 0 <;> simp [h0]
    · simp [hj]
  simp only [h, Finset.sum_sub_distrib]
  simp [hp]

private theorem cut_split (ρ : Equiv.Perm (Fin (n+3))) (π : Equiv.Perm (Fin (n+2)))
    (x : Fin (n+2) → ℝ) (b : ℝ) (i : Fin (n+1))
    (h0 : π (0 : Fin (n+1)).castSucc < π i.castSucc ↔ i ≠ 0)
    (hs : ∀ j : Fin (n+1), ρ (small j) < ρ (small i) ↔ π j.castSucc < π i.castSucc)
    (he : ¬ρ (extra n) < ρ (small i))
    (hl : ρ (Fin.last (n+2)) < ρ (small i) ↔ π (Fin.last (n+1)) < π i.castSucc) :
    cut ρ (split x b) (small i) = cut π x i.castSucc - (if i = 0 then 0 else b) := by
  unfold cut
  simp only [Finset.sum_filter, Fin.sum_univ_castSucc (n := n+2),
    Fin.sum_univ_castSucc (n := n+1), small_eq, extra_eq, split_last,
    hs, hl, he, ite_false, add_zero]
  rw [shifted_sum x b i (fun j => π j.castSucc < π i.castSucc) h0,
    sub_add_eq_add_sub]

theorem top_small (x : Fin (n+2) → ℝ) (b : ℝ) (i : Fin (n+1)) :
    cut 1 (split x b) (small i) = cut 1 x i.castSucc - (if i = 0 then 0 else b) := by
  apply cut_split
  · change 0 < i.val ↔ i ≠ 0
    rw [Nat.pos_iff_ne_zero, Ne, Ne, Fin.ext_iff, Fin.val_zero]
  · intro j
    rfl
  · change ¬n+1 < i.val
    exact (not_lt.mpr i.isLt.le)
  · change n+2 < i.val ↔ n+1 < i.val
    omega

theorem bottom_small (x : Fin (n+2) → ℝ) (b : ℝ) (i : Fin (n+1)) :
    cut (oddOrder n) (split x b) (small i) =
    cut (evenOrder n) x i.castSucc - (if i = 0 then 0 else b) := by
  apply cut_split
  · simp only [Fin.lt_def, evenOrder_val, Fin.val_castSucc, Fin.val_zero, Ne, Fin.ext_iff]
    split_ifs <;> omega
  · intro j
    simp only [Fin.lt_def, oddOrder_val, evenOrder_val, small, Fin.val_castSucc]
    split_ifs <;> omega
  · have he : (oddOrder n (extra n)).val = n+2 := by
      simp [oddOrder_val, extra]
    rw [Fin.lt_def, he]
    exact not_lt.mpr (Nat.le_of_lt_succ (oddOrder n (small i)).isLt)
  · simp only [Fin.lt_def, oddOrder_val, evenOrder_val, small, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> omega

private theorem cut_max {m : ℕ} (π : Equiv.Perm (Fin (m+1))) {x : Fin (m+1) → ℝ}
    (hs : ∑ i, x i = 1) (i : Fin (m+1)) (hi : (π i).val = m) :
    cut π x i = 1 - x i := by
  let s := Finset.univ.filter fun j => π j < π i
  have h : insert i s = Finset.univ := by
    ext j
    simp only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    apply or_iff_not_imp_left.mpr
    intro hj
    apply lt_of_le_of_ne _ (π.injective.ne hj)
    rw [Fin.le_def, hi]
    exact Nat.le_of_lt_succ (π j).isLt
  have ht := Finset.sum_insert (s := s) (f := x) (a := i) (by simp [s])
  rw [h, hs] at ht
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans ht.symm)

theorem top_last {m : ℕ} {x : Fin (m+1) → ℝ} (hx : Normalized x) :
    cut 1 x (Fin.last m) = 1 - x (Fin.last m) := cut_max 1 hx.2 _ rfl

theorem top_extra {x : Fin (n+2) → ℝ} (hx : Normalized x) (b : ℝ) :
    cut 1 (split x b) (extra n) = 1 - x (Fin.last (n+1)) - b := by
  have h := cut_next 1 (split x b) (i := extra n) (j := Fin.last (n+2)) rfl
  rw [cut_max 1 ((split_sum x b).trans hx.2) (Fin.last (n+2)) rfl,
    split_extra, split_last] at h
  exact eq_sub_iff_add_eq.mpr h

theorem bottom_extra {x : Fin (n+2) → ℝ} (hx : Normalized x) (b : ℝ) :
    cut (oddOrder n) (split x b) (extra n) = 1 - b := by
  rw [cut_max (oddOrder n) ((split_sum x b).trans hx.2) (extra n), split_extra]
  simp [oddOrder_val, extra]

private theorem cut_min {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m → ℝ)
    (i : Fin m) (hi : (π i).val = 0) : cut π x i = 0 := by
  simp [cut, Fin.lt_def, hi]

theorem bottom_last (x : Fin (n+2) → ℝ) :
    cut (evenOrder n) x (Fin.last (n+1)) = 0 := by
  apply cut_min
  simp [evenOrder_val]

theorem bottom_last_odd (y : Fin (n+3) → ℝ) :
    cut (oddOrder n) y (Fin.last (n+2)) = 0 := by
  apply cut_min
  simp [oddOrder_val]

theorem bottom_first (x : Fin (n+2) → ℝ) :
    cut (evenOrder n) x 0 = x (Fin.last (n+1)) := by
  rw [← cut_next (evenOrder n) x (i := Fin.last (n+1)) (j := 0), bottom_last, zero_add]
  simp [evenOrder_val]

theorem bottom_first_odd (y : Fin (n+3) → ℝ) :
    cut (oddOrder n) y 0 = y (Fin.last (n+2)) := by
  rw [← cut_next (oddOrder n) y (i := Fin.last (n+2)) (j := 0), bottom_last_odd, zero_add]
  simp [oddOrder_val]

end PMix.Origin
