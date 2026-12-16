module
public import Katznelson.GateChoice

/-! The independent randomizing terms cancel in the additive tag. At a low place the signed displacement has residue one before reversal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

open Reading
open Finset

def value (K : Cut) (x : View) (i : ℕ) := Reading.unit (choice K x i (K.k i))

def tag (K : Cut) (x : View) : Code :=
  ∑ i ∈ range K.n, (K.z i + (x.w i : ZMod 5) • value K x i)

def spike (i t : ℕ) : ZMod 5 := if t = i then 1 else 0

theorem spike_sum {K : Cut} (x : View) {i : ℕ} (hi : i < K.n) :
    ∑ t ∈ range K.n, spike i t • value K x t = value K x i := by
  simp only [spike,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_range,ite_eq_left hi]

theorem increment {K : Cut} {x y : View} {f : ℕ → ZMod 5}
    (hs : choice K y = choice K x)
    (hd : ∀ i < K.n, (y.w i : ZMod 5) - (x.w i : ZMod 5) = f i) :
    tag K y - tag K x = ∑ i ∈ range K.n, f i • value K x i := by
  rw [tag,tag,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [add_sub_add_left_eq_sub,show value K y i = value K x i by unfold value; rw [hs],
    ← sub_smul,hd i (mem_range.mp hi)]

theorem single_value {K : Cut} {x y : View} {i : ℕ} (hi : i < K.n)
    (hs : choice K y = choice K x)
    (hd : ∀ t < K.n, (y.w t : ZMod 5) - (x.w t : ZMod 5) = spike i t) :
    tag K y - tag K x = value K x i :=
  (increment hs hd).trans (spike_sum x hi)

theorem double_value {K : Cut} {x y : View} {i j : ℕ} (hi : i < K.n) (hj : j < K.n)
    (hs : choice K y = choice K x)
    (hd : ∀ t < K.n, (y.w t : ZMod 5) - (x.w t : ZMod 5) = spike i t - spike j t) :
    tag K y - tag K x = value K x i - value K x j := by
  rw [increment (f:=fun t => spike i t - spike j t) hs hd]
  simp only [sub_smul,Finset.sum_sub_distrib,spike_sum x hi,spike_sum x hj]

theorem residue {M N : ℤ} (h : (M : ZMod 5) = 1) (e : (N : ZMod 5) = 0) (b b' : ℤ) :
    ((M+N*(b'-b) : ℤ) : ZMod 5) = 1 := by simp [h,e]

end Katznelson.Palette
end
