module

public import PMix.OriginCuts
public import PMix.Conjugacy

/-! Section 12: the pointwise intertwining on the half-open unit interval.
There is no hypothesis that the origin shift is smaller than the last width.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter

namespace PMix.Origin
variable {n : ℕ} {x : Fin (n+2) → ℝ} {b t : ℝ}

theorem first_cut {m : ℕ} (z : Fin (m+1) → ℝ) : cut 1 z 0 = 0 := by
  simp [cut]

theorem zero_width_le_last_cut (hx : Normalized x) :
    x 0 ≤ 1 - x (Fin.last (n+1)) := by
  have h := cut_sep 1 hx (i := 0) (j := Fin.last (n+1)) (by
    change (0 : Fin (n+2)) < Fin.last (n+1)
    rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
    omega)
  rwa [first_cut, zero_add, top_last hx] at h

theorem split_tail (hx : Normalized x) (hb : 0 < b) (hb' : b < x 0)
    (lo : 1 - x (Fin.last (n+1)) - b ≤ t) (hi : t < 1) :
    exchange (oddOrder n) (split x b) t =
      if t < 1 - x (Fin.last (n+1)) then t + x (Fin.last (n+1))
      else t + x (Fin.last (n+1)) - 1 := by
  have hy := normalized hx hb hb'
  split
  next h =>
    have hm : t ∈ src (split x b) (extra n) := by
      rw [src, top_extra hx, split_extra, sub_add_cancel]
      exact ⟨lo,h⟩
    rw [exchange_apply _ hy hm, offset, top_extra hx, bottom_extra hx]
    ring
  next h =>
    have hm : t ∈ src (split x b) (Fin.last (n+2)) := by
      rw [src, top_last hy, split_last, sub_add_cancel]
      exact ⟨le_of_not_gt h,hi⟩
    rw [exchange_apply _ hy hm, offset, top_last hy, bottom_last_odd, split_last]
    ring

theorem shift_first (hx : Normalized x) (hb : 0 < b) (hb' : b < x 0)
    (ht : t ∈ src x 0) :
    shiftOrigin b (exchange (evenOrder n) x t) =
    exchange (oddOrder n) (split x b) (shiftOrigin b t) := by
  have hy := normalized hx hb hb'
  rw [exchange_apply _ hx ht, offset, bottom_first, first_cut, sub_zero]
  rw [src, first_cut, zero_add, mem_Ico] at ht
  have hp := hx.1 (Fin.last (n+1))
  by_cases h : t < b
  · rw [shiftOrigin, shiftOrigin, ite_eq_left h, split_tail hx hb hb' (by linarith [ht.1]) (by linarith)]
    split_ifs <;> linarith
  · have hm : t - b ∈ src (split x b) 0 := by
      have h0 : split x b 0 = x 0 - b := by simpa [small] using split_small x b 0
      rw [src, first_cut, zero_add, h0]
      exact ⟨sub_nonneg.mpr (not_lt.mp h),sub_lt_sub_right ht.2 _⟩
    rw [shiftOrigin, shiftOrigin, ite_eq_right h, ite_eq_right (by linarith : ¬ t + x (Fin.last (n+1)) < b),
      exchange_apply _ hy hm, offset, bottom_first_odd, split_last, first_cut]
    ring

theorem shift_last (hx : Normalized x) (hb : 0 < b) (hb' : b < x 0)
    (ht : t ∈ src x (Fin.last (n+1))) :
    shiftOrigin b (exchange (evenOrder n) x t) =
    exchange (oddOrder n) (split x b) (shiftOrigin b t) := by
  rw [exchange_apply _ hx ht, offset, bottom_last, top_last hx]
  rw [src, top_last hx, sub_add_cancel, mem_Ico] at ht
  have h : ¬ t < b := not_lt.mpr (hb'.le.trans ((zero_width_le_last_cut hx).trans ht.1))
  rw [shiftOrigin, shiftOrigin, ite_eq_right h,
    split_tail hx hb hb' (sub_le_sub_right ht.1 b) (by linarith [ht.2])]
  split_ifs <;> linarith

theorem shift_middle (hx : Normalized x) (hb : 0 < b) (hb' : b < x 0)
    {i : Fin (n+1)} (hi : i ≠ 0) (ht : t ∈ src x i.castSucc) :
    shiftOrigin b (exchange (evenOrder n) x t) =
    exchange (oddOrder n) (split x b) (shiftOrigin b t) := by
  have hy := normalized hx hb hb'
  rw [exchange_apply _ hx ht]
  rw [src, mem_Ico] at ht
  have hv : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
  have ha : x 0 ≤ cut 1 x i.castSucc := by
    have hh := cut_sep 1 hx (i := 0) (j := i.castSucc) hv
    rwa [first_cut, zero_add] at hh
  have hbottom : evenOrder n 0 < evenOrder n i.castSucc := by
    rw [Fin.lt_def, evenOrder_val, evenOrder_val, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> omega
  have htarget := cut_sep _ hx hbottom
  have hbt : ¬ t < b := not_lt.mpr (hb'.le.trans (ha.trans ht.1))
  have hbt' : ¬ t + offset (evenOrder n) x i.castSucc < b := by
    unfold offset
    linarith [cut_nonneg (evenOrder n) hx 0, ht.1]
  have hm : t - b ∈ src (split x b) (small i) := by
    rw [src, top_small, split_small, ite_eq_right hi, ite_eq_right hi, sub_zero, mem_Ico]
    constructor <;> linarith [ht.1,ht.2]
  rw [shiftOrigin, shiftOrigin, ite_eq_right hbt, ite_eq_right hbt', exchange_apply _ hy hm,
    offset, offset, bottom_small, top_small, ite_eq_right hi]
  ring

theorem intertwine (hx : Normalized x) (hb : 0 < b) (hb' : b < x 0)
    (ht : t ∈ Ico 0 1) :
    shiftOrigin b (exchange (evenOrder n) x t) =
    exchange (oddOrder n) (split x b) (shiftOrigin b t) := by
  rw [← src_cover hx] at ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  revert hi
  refine Fin.lastCases (shift_last hx hb hb') (fun j ↦ ?_) i
  by_cases h : j = 0
  · subst j
    exact shift_first hx hb hb'
  exact shift_middle hx hb hb' h

theorem transfer (hx : Normalized x) (hb : 0 < b) (hb' : b < x 0)
    (hp : simultaneous (exchange (evenOrder n) x)) :
    simultaneous (exchange (oddOrder n) (split x b)) := by
  have hb1 : b < 1 := by linarith [zero_width_le_last_cut hx, hx.1 (Fin.last (n+1))]
  refine hp.factor (exchange_preserves _ hx) (exchange_preserves _ (normalized hx hb hb'))
    (shiftOrigin_preserves hb hb1) ?_
  have hI : ∀ᵐ t ∂μ, t ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  exact hI.mono fun _ ht ↦ intertwine hx hb hb' ht

end PMix.Origin
