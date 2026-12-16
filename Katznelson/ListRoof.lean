module
public import Katznelson.ListLayout

/-! Fix the high digits of the block and the ordinary digits of the pivot. The randomizing digit never changes a mask at or above the pivot. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

structure Roof (t : ℕ) where
  n : ℕ
  above : t < n
  z : Digits

variable {t : ℕ}
namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def mix : Digits where
  w i := if i < t then b.w i else R.z.w i
  x i := if i < t then b.x i else R.z.x i
  d i := if i < t then b.d i else if i = t then d else R.z.d i

theorem low {i : ℕ} (hi : i < t) : (R.mix b d).w i = b.w i ∧
    (R.mix b d).x i = b.x i ∧ (R.mix b d).d i = b.d i := by simp [mix,hi]

theorem high {i : ℕ} (hi : t ≤ i) :
    (R.mix b d).w i = R.z.w i ∧ (R.mix b d).x i = R.z.x i := by
  simp [mix,not_lt.mpr hi]

theorem beyond {i : ℕ} (hi : t < i) : (R.mix b d).d i = R.z.d i := by
  simp [mix,hi.ne',not_lt.mpr hi.le]

theorem pivot : (R.mix b d).d t = d := by simp [mix]

end Roof

open Routing.Layout
variable {A : Fleet} (h : Ready A)

theorem pour_eq {z y : Digits} {i : ℕ} (hx : z.x i = y.x i) (hd : z.d i = y.d i) :
    (layout A).pour h z i = (layout A).pour h y i := by
  simp only [pour,current,hx,hd]

theorem pour_zero (z : Digits) {i j : ℕ} (hij : i ≤ j) :
    (layout A).pour h z i j = 0 := by simp [pour,spill,not_lt.mpr hij]

theorem upper_mask (R : Roof t) (b : Digits) (d : ℤ) {i : ℕ} (hi : t ≤ i) :
    (layout A).masks h R.n (R.mix b d) i = (layout A).masks h R.n R.z i := by
  simp only [masks,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rcases le_or_gt j i with hj|hj
  · rw [pour_zero _ _ hj,pour_zero _ _ hj]
  rw [pour_eq h (R.high b d (hi.trans hj.le)).2 (R.beyond b d (hi.trans_lt hj))]

end Katznelson.Refresh
end
