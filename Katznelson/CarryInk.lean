module
public import Katznelson.Defs
public import Mathlib.Data.ZMod.Basic

/-! Section 16. Strip widths C j use C = 2 or C = 3B*. All inequalities are over integers, including the floor cuts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Carry
open Finset

abbrev Slot := Fin 10
abbrev Gauge := Slot → ZMod 11

def index (j : Slot) : ℤ := j.val + 1
def width (C : ℤ) (j : Slot) := index j * C
def cut (Q : ℤ) (j : Slot) := (30 * Q + 3 * (index j * Q)) / 100

def strip (Q C u : ℤ) (j : Slot) : Prop := u < width C j ∨ Q - width C j ≤ u

instance (Q C u : ℤ) (j : Slot) : Decidable (strip Q C u j) := by unfold strip; infer_instance

def paint (Q C u : ℤ) : Gauge := fun j =>
  if strip Q C u j then 0 else if u < cut Q j then -1 else 1

theorem index_bounds (j : Slot) : 1 ≤ index j ∧ index j ≤ 10 := by
  unfold index
  omega

theorem widths {C : ℤ} (h : 0 ≤ C) (j : Slot) : C ≤ width C j ∧ width C j ≤ 10*C := by
  obtain ⟨a,b⟩ := index_bounds j
  unfold width
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right a h,
    mul_le_mul_of_nonneg_right b h⟩

theorem width_gap {C : ℤ} (h : 0 ≤ C) {i j : Slot} (e : i < j) :
    width C i + C ≤ width C j := by
  have hh : index i+1 ≤ index j := by change i.val < j.val at e; unfold index; omega
  simpa only [width,add_mul,one_mul] using mul_le_mul_of_nonneg_right hh h

theorem cuts {Q : ℤ} (h : 100 ≤ Q) (j : Slot) : Q ≤ 4*cut Q j ∧ 4*cut Q j ≤ 3*Q := by
  obtain ⟨a,b⟩ := index_bounds j
  have h' : 0 ≤ Q := by omega
  have := mul_le_mul_of_nonneg_right a h'
  have := mul_le_mul_of_nonneg_right b h'
  unfold cut
  omega

theorem cut_gap {Q : ℤ} (h : 100 ≤ Q) {i j : Slot} (e : i < j) :
    100*(cut Q j - cut Q i) ≥ Q := by
  have hh : index i+1 ≤ index j := by change i.val < j.val at e; unfold index; omega
  have ha := mul_le_mul_of_nonneg_right hh (by omega : 0 ≤ Q)
  rw [add_mul,one_mul] at ha
  unfold cut
  omega

theorem paint_zero (Q C u : ℤ) (j : Slot) : paint Q C u j = 0 ↔ strip Q C u j := by
  rw [paint]
  split_ifs <;> simp_all <;> decide

variable {Q C u v : ℤ}

theorem shifted {i : Slot} (h : paint Q C u i ≠ paint Q C v i)
    (huv : u ≤ v) :
    (u < width C i ∧ width C i ≤ v) ∨
    (u < cut Q i ∧ cut Q i ≤ v) ∨
    (u < Q - width C i ∧ Q - width C i ≤ v) := by
  unfold paint strip at h
  split_ifs at h <;> first | contradiction | omega

theorem small_le {i j : Slot} (e : i < j) (hc : 0 < C) (hq : 1000*C ≤ Q)
    (a : u ≤ v) (b : v-u ≤ C)
    (hi : paint Q C u i ≠ paint Q C v i) (hj : paint Q C u j ≠ paint Q C v j) :
    False := by
  have h : 100 ≤ Q := by omega
  have := cut_gap h e
  have := width_gap hc.le e
  obtain ⟨_,wi⟩ := widths hc.le i
  obtain ⟨_,wj⟩ := widths hc.le j
  obtain ⟨ci,ci'⟩ := cuts h i
  obtain ⟨cj,cj'⟩ := cuts h j
  rcases shifted hi a with x | x | x <;> rcases shifted hj a with y | y | y <;> omega


def ink (g : Gauge) := univ.filter fun i => g i ≠ 0

@[simp] theorem mem_ink {g : Gauge} {i : Slot} : i ∈ ink g ↔ g i ≠ 0 := by simp [ink]

@[simp] theorem mem_change {i : Slot} : i ∈ ink (paint Q C v - paint Q C u) ↔
    paint Q C u i ≠ paint Q C v i := by rw [mem_ink,Pi.sub_apply,sub_ne_zero,ne_comm]

theorem ink_triangle (a b : Gauge) : (ink (a+b)).card ≤ (ink a).card + (ink b).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro j hj
  simp only [mem_ink,mem_union,Pi.add_apply] at hj ⊢
  by_contra! h
  exact hj (by rw [h.1,h.2,add_zero])

theorem small (hc : 0 < C) (hq : 1000*C ≤ Q) (h : |v-u| ≤ C) :
    (ink (paint Q C v - paint Q C u)).card ≤ 1 := by
  have := le_abs_self (v-u)
  have := neg_le_abs (v-u)
  apply card_le_one.mpr
  have hn (i j : Slot) (hi : paint Q C u i ≠ paint Q C v i)
      (hj : paint Q C u j ≠ paint Q C v j) (e : i < j) : False := by
    rcases le_total u v with huv|huv
    · exact small_le e hc hq huv (by omega) hi hj
    exact small_le e hc hq huv (by omega) (Ne.symm hi) (Ne.symm hj)
  intro i hi j hj
  rw [mem_change] at hi hj
  exact le_antisymm (not_lt.mp (hn j i hj hi)) (not_lt.mp (hn i j hi hj))

theorem interior (h : 100*|v-u| < Q) (hq : 100 ≤ Q)
    (hu : ∀ i, ¬ strip Q C u i) (hv : ∀ i, ¬ strip Q C v i) :
    (ink (paint Q C v - paint Q C u)).card ≤ 1 := by
  have := le_abs_self (v-u)
  have := neg_le_abs (v-u)
  apply card_le_one.mpr
  have hn (i j : Slot) (hi : paint Q C u i ≠ paint Q C v i)
      (hj : paint Q C u j ≠ paint Q C v j) (e : i < j) : False := by
    have he := cut_gap hq e
    rw [paint,paint,ite_eq_right (hu i),ite_eq_right (hv i)] at hi
    rw [paint,paint,ite_eq_right (hu j),ite_eq_right (hv j)] at hj
    split_ifs at hi hj <;> first | contradiction | omega
  intro i hi j hj
  rw [mem_change] at hi hj
  exact le_antisymm (not_lt.mp (hn j i hj hi)) (not_lt.mp (hn i j hi hj))

theorem ink_all {g : Gauge} (h : ∀ i, g i ≠ 0) : (ink g).card = 10 := by
  simp [ink,h,Slot]

end Katznelson.Carry
end
