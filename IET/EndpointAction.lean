module
public import IET.EndpointMove
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Contravariant action on endpoint increments

For a twisted cochain with inverse character the pairing with the increments
is unchanged by a right move. This checks the inverse-transpose direction
without ever expanding the inverse of a long prefix product.
-/

@[expose] public section

namespace IET.Endpoint
noncomputable section
open Finset

variable {ι F : Type*} [DecidableEq ι] [Field F]
  {q : ι → Fˣ} {d : Data ι F} {a b : ι}

def invGain (q : ι → Fˣ) (i : ι) := (q i)⁻¹

theorem top_axis (he : d.R a = d.r b) (hd : Fits q d) (i : ι) :
    cycle (topMove q d a b) i =
      cycle d i - if i = a then cycle d b / (q b : F) else 0 := by
  by_cases hi : i = a
  · subst i
    simp only [cycle, topMove, Function.update_self, ite_true, he, hd b]
    have hb := (q b).ne_zero
    field_simp
    ring
  simp [cycle, topMove, hi]

theorem bottom_axis (hab : a ≠ b) (i : ι) :
    cycle (bottomMove q d a b) i =
      cycle d i + (if i = a then ((q b : F)-1)*cycle d a else 0) -
        if i = b then (q b : F)*cycle d a else 0 := by
  by_cases hi : i = a
  · subst i
    simp [cycle, bottomMove, hab]
    ring
  by_cases hi' : i = b
  · subst i
    simp [cycle, bottomMove, hab.symm]
    ring
  simp [cycle, bottomMove, hi, hi']

variable [Fintype ι]

theorem prefix_pair (a b j : ι) (q : ι → Fˣ) (x y : ι → F) :
    (∑ i, prefixAct (invGain q) a b j x i * y i) =
      (∑ i, x i * y i) + (x b + (q b : F)⁻¹ * x a - x j) * y j := by
  rw [← Finset.sum_erase_add _ _ (mem_univ j), ← Finset.sum_erase_add _ (fun i => x i * y i)
    (mem_univ j)]
  have hh : ∀ i ∈ univ.erase j, prefixAct (invGain q) a b j x i * y i = x i * y i :=
    fun i hi => by simp [prefixAct, (mem_erase.mp hi).1]
  rw [sum_congr rfl hh]
  simp only [prefixAct, Function.update_self, invGain, Units.val_inv_eq_inv_val]
  ring

theorem top_pair (hab : a ≠ b) (he : d.R a = d.r b) (hd : Fits q d) (x : ι → F) :
    (∑ i, prefixAct (invGain q) a b b x i * cycle (topMove q d a b) i) =
      ∑ i, x i * cycle d i := by
  rw [prefix_pair]
  simp only [top_axis he hd, hab.symm, ite_false, sub_zero, mul_sub,
    mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

theorem bottom_pair (hab : a ≠ b) (d : Data ι F) (q : ι → Fˣ) (x : ι → F) :
    (∑ i, prefixAct (invGain q) a b a x i * cycle (bottomMove q d a b) i) =
      ∑ i, x i * cycle d i := by
  rw [prefix_pair]
  simp only [bottom_axis hab, hab, ite_false, ite_true, sub_zero, mul_sub, mul_add,
    mul_ite, mul_zero, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ]
  have hb := (q b).ne_zero
  field_simp
  ring

end
end IET.Endpoint
