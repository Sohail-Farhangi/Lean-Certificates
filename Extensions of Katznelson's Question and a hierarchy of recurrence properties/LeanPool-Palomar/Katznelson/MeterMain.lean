module
public import Katznelson.Ticks
public import Katznelson.Address

/-! The auxiliary factor of the finite rotation lemma. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

namespace Moduli
variable {n M r m : ℕ} {κ : ℝ} (A : Moduli n M)

def w (j : Fin n) : A.W := Pi.single j 1

def tick (p : Axis n r) (i : Fin n) : ℤ :=
  if i = p.lead then (r:ℤ) else if i ∈ p.rest then -1 else 0

theorem delta_at (p : Axis n r) (i : Fin n) :
    p.delta A.w i = ↑(tick p i) := by
  rw [Axis.delta,Finset.sum_apply]
  simp only [Pi.sub_apply,sum_sub_distrib,sum_const,p.size,tick]
  have h : ∑ j ∈ p.rest, A.w j i = if i ∈ p.rest then 1 else 0 := by
    by_cases hi : i ∈ p.rest
    · rw [sum_eq_single_of_mem i hi]
      · simp [w,hi]
      intro j _ hji
      exact Pi.single_eq_of_ne hji.symm _
    rw [ite_eq_right hi]
    exact sum_eq_zero (fun j hj => Pi.single_eq_of_ne (by rintro rfl; contradiction) _)
  rw [h]
  by_cases hi : i = p.lead
  · subst i
    simp [w,p.skip]
  simp [hi,w]
  split <;> simp

theorem nonzero (hr : 0 < r) (hM : r ≤ M^2) (p : Axis n r) :
    p.delta A.w ≠ 0 := by
  intro h
  have he := congrFun h p.lead
  rw [delta_at,tick,ite_eq_left rfl,Int.cast_natCast,Pi.zero_apply] at he
  have ht := congrArg ZMod.val he
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (hM.trans_lt (A.spec _).2.1),
    ZMod.val_zero] at ht
  omega

theorem tick_ok (O : Outer m κ) (hr : 0 < r) (hν : 2 ≤ (r:ℝ)*O.S.ν)
    (hl : (r:ℝ)*O.S.P ≤ O.S.ν*M) (hM : 1 ≤ M)
    (p : Axis n r) (i : Fin n) :
    |(tick p i:ℝ)*rate (A.p (.inr i)) O.S.P r - lead (some p.lead) i| ≤ O.S.ν := by
  let u := A.p (.inr i)
  have hu : M ≤ u := (show M ≤ M^2 by nlinarith).trans (A.spec _).2.1.le
  have he := rate_ok (NeZero.pos u) O.S.hp hr (hl.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) O.S.hn.le))
  by_cases hi : i = p.lead
  · subst i
    simpa [lead,tick,u] using he
  have hb : |rate u O.S.P r| ≤ O.S.ν := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
    rw [← abs_of_pos (show (0:ℝ) < r by positivity),← abs_mul,
      abs_of_pos (show (0:ℝ) < r by positivity)]
    have ha := abs_le.mp he
    have hs := O.S.small
    rw [abs_le]
    constructor <;> linarith
  by_cases ht : i ∈ p.rest
  · simpa [tick,lead,hi,Ne.symm hi,ht,u] using hb
  simpa [tick,lead,hi,Ne.symm hi,ht] using O.S.hn.le

def meter (O : Outer m κ) (hr : 0 < r) (hν : 2 ≤ (r:ℝ)*O.S.ν)
    (hl : (r:ℝ)*O.S.P ≤ O.S.ν*M) (hM : 1 ≤ M) (hm : r ≤ M^2) : Meter O A.w r where
  value := fun k x => if hk : k < n then readout O.S.P r (x ⟨k,hk⟩) else 0
  step := by
    intro p k x
    by_cases hk : k < n
    · simp only [current,dite_eq_left hk]
      exact readout_ok (by rw [Pi.add_apply,delta_at]) (A.tick_ok O hr hν hl hM p ⟨k,hk⟩)
    refine ⟨0,?_⟩
    simpa [current,hk] using O.S.hn.le
  nz := A.nonzero hr hm

end Moduli

end Katznelson.FiniteRotation
end
