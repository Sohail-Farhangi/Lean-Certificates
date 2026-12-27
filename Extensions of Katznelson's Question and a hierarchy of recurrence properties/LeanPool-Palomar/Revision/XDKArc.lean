module
public import Revision.XDKDegree

/-! The unit character at an irrational frequency, applied to polynomial arguments. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Polynomial
def e (a : ℝ) : ℂ := (AddCircle.toCircle (a : UnitAddCircle) : ℂ)
theorem unit_e (a : ℝ) : ‖e a‖ = 1 := Circle.norm_coe _
theorem add_e (a b : ℝ) : e (a+b) = e a * e b := by
  rw [e,AddCircle.coe_add,AddCircle.toCircle_add,Circle.coe_mul]; rfl
theorem sub_e (a b : ℝ) : e (a-b) = e a * conj (e b) := by
  rw [sub_eq_add_neg,add_e]
  simp only [e,AddCircle.coe_neg,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
theorem irrat_e {a : ℝ} (ha : Irrational a) : e a ≠ 1 := by
  intro h
  have ht : AddCircle.toCircle (a : UnitAddCircle) = AddCircle.toCircle (0 : UnitAddCircle) := by
    rw [AddCircle.toCircle_zero]
    exact Subtype.ext h
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp
    (AddCircle.injective_toCircle one_ne_zero ht)
  rw [zsmul_eq_mul,mul_one] at hm
  exact ha.ne_int _ hm.symm

def beat (α : ℝ) (p : Polynomial ℤ) (n : ℤ) := e ((↑(p.eval n) : ℝ)*α)
theorem beat_diff (α : ℝ) (p : Polynomial ℤ) (a b n : ℤ) :
    beat α p (n+a) * conj (beat α p (n+b)) = beat α (taylor a p - taylor b p) n := by
  rw [beat,beat,beat,eval_sub,taylor_eval,taylor_eval,Int.cast_sub,sub_mul,sub_e]

end Katznelson.Steps.Bands
end
