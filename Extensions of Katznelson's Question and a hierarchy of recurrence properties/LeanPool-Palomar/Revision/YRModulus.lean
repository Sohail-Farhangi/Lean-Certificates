module
public import Revision.YRPower
public import Revision.AYCount
public import Mathlib.Algebra.Polynomial.Div

/-! A joint root modulo a period produces a progression on which every polynomial is divisible by the period. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.RationalPart
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Joining ZeroMean.Realized
variable {Z : Process} {J : Law Z}

open _root_.Katznelson.Lifting.Averaging.Positive
def along (d a : ℤ) (p : Poly) := (taylor a p).comp (C d * X)

theorem along_deg {d : ℤ} (hd : d ≠ 0) (a : ℤ) (p : Poly) :
    (along d a p).natDegree = p.natDegree := by
  rw [along,natDegree_comp,natDegree_C_mul hd,natDegree_X,mul_one,natDegree_taylor]

theorem along_eval (d a : ℤ) (p : Poly) (n : ℤ) :
    (along d a p).eval n = p.eval (d*n+a) := by
  rw [along,eval_comp,eval_mul,eval_C,eval_X,taylor_eval]

theorem multiple {F : List Poly} (h : JointRoot F) {d : ℤ} (hd : d ≠ 0) :
    ∃ a, ∀ p ∈ F, ∀ n, d ∣ (along d a p).eval n := by
  obtain ⟨a,ha⟩ := h d.natAbs (Int.natAbs_pos.mpr hd)
  refine ⟨a,fun p hp n => ?_⟩
  rw [along_eval]
  have hh := sub_dvd_eval_sub (d*n+a) a p
  rw [add_sub_cancel_right] at hh
  have hv := dvd_add ((dvd_mul_right d n).trans hh) (Int.natAbs_dvd.mp (ha p hp))
  rwa [sub_add_cancel] at hv

theorem const_zero {F : List Poly} (h : JointRoot F) {p : Poly} (hp : p ∈ F)
    (he : p.natDegree = 0) : p = 0 := by
  rw [eq_C_of_natDegree_eq_zero he]
  obtain ⟨n,hn⟩ := h ((p.coeff 0).natAbs+1) (by omega)
  have hh := hn p hp
  rw [eq_C_of_natDegree_eq_zero he,eval_C,coeff_C_zero] at hh
  suffices p.coeff 0 = 0 by rw [this,map_zero]
  by_contra hz
  have := Int.le_of_dvd (show (0:ℤ) < (p.coeff 0).natAbs by have := Int.natAbs_pos.mpr hz; omega) (Int.dvd_natAbs.mpr hh)
  omega


end Katznelson.Lifting.Averaging.RationalPart
end
