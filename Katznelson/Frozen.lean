module
public import Katznelson.Chain

/-! Freeze all inputs following a prefix. The terminal can be
chosen once for the entire time window. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)

theorem freeze {j n : ℕ} (hn : j ≤ n) (x : ℤ) (w : Spin) :
    ∃ u : Spin, (∀ a ≤ j, (C.A n).F a x w = (C.A j).F a x u) ∧ ∀ a ≤ j, ∀ t : ℤ, |(t:ℝ)| ≤ (C.A j).T →
      dist ((C.A n).F a (x+t) w) ((C.A j).F a (x+t) u) ≤ C.err j - C.err n := by
  induction n,hn using Nat.le_induction generalizing w with
  | base => exact ⟨w,by simp⟩
  | succ n h ih =>
    obtain ⟨u,h0,hu⟩ := ih ((C.E n).more x w)
    refine ⟨u,fun a ha => ?_,fun a ha t ht => ?_⟩
    · rw [C.succ n,(C.E n).step _ _ (ha.trans h),h0 a ha]
    rw [C.succ n]
    have he := (C.E n).freeze (ha.trans h) x w (ht.trans (Nat.cast_le.mpr
      (C.grows.monotone h)))
    apply (dist_triangle _ _ _).trans ((add_le_add he (hu a ha t ht)).trans ?_)
    linarith

theorem short (n : ℕ) (x : ℤ) (w : Spin) (i : Fin 4) :
    Near (hopf ((C.A n).F 0 x w)) (hopf ((C.A n).F 0 (x+i.val) w)) := by
  obtain ⟨u,he,h⟩ := C.freeze (Nat.zero_le n) x w
  have hi : |((i.val:ℤ):ℝ)| ≤ (C.A 0).T := by
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact Nat.cast_le.mpr (i.isLt.le.trans (C.A 0).initial)
  have hh := h 0 le_rfl _ hi
  specialize he 0 le_rfl
  rw [C.base] at he hh
  apply C.unit
  rw [he,dist_comm]
  exact hh.trans (sub_le_self _ (C.pos _).le)

theorem flipped {n j : ℕ} (hj : j < n) (x : ℤ) (w : Spin) {s : ℤ}
    (hs : s ∈ (C.E j).V.S) :
    Near (hopf ((C.A n).F 0 (x+s) w)) (-hopf ((C.A n).F 0 x w)) := by
  obtain ⟨u,he,h⟩ := C.freeze (show j+1 ≤ n from hj) x w
  have ht := ((C.E j).V.legal s hs).2.2
  have hu : |(s:ℝ)| ≤ (C.A (j+1)).T := by
    rw [C.succ j]
    exact ht.le.trans (Nat.cast_le.mpr
      (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide : 0 < 2) (C.E j).H.long)))
  have hh := h 0 (Nat.zero_le _) _ hu
  specialize he 0 (Nat.zero_le _)
  rw [C.succ j] at he hh
  rw [he,← hopf_turn]
  apply C.unit
  exact (dist_triangle _ _ _).trans ((add_le_add hh ((C.E j).rotate hs x u)).trans
    (by linarith [C.dec.antitone (Nat.zero_le j),C.pos n]))

end Chain

end Katznelson.Tower
end
