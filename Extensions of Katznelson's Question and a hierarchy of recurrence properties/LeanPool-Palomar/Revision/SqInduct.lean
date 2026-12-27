module
public import Revision.Run

/-! Successive finite approximants stabilize at earlier square nodes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


theorem run {a : Plane} (ha : Total a) : Nonempty (Run a) := by
  let b (j : ℕ) (f : C(Torus,ℝ)) : C(Torus,ℝ) := (patch ha j (residue a f)).choose
  let G : ℕ → C(Torus,ℝ) := Nat.rec (motive:=fun _ => C(Torus,ℝ)) 0 (fun j f => f + b j f)
  refine ⟨⟨G,fun j => b j (G j),rfl,fun j => rfl,fun j => ?_⟩⟩
  exact (patch ha j (residue a (G j))).choose_spec

variable {a : Plane} (R : Run a)
theorem Run.value (j : ℕ) (i : ℕ) (hi : 0 < i) (hj : i < 2^j) :
    i^2 • a.2 + (R.F j (i^2 • a.1) : Torus) = halfTurn := by
  induction j with
  | zero => simp at hj; omega
  | succ j ih =>
    rw [R.next,ContinuousMap.add_apply,AddCircle.coe_add]
    by_cases h : i < 2^j
    · rw [(R.fix j).previous i h,AddCircle.coe_zero,add_zero]
      exact ih h
    rw [(R.fix j).current i (not_lt.mp h) hj]
    unfold residue
    abel

theorem Run.limit_value {i : ℕ} (hi : 0 < i) (h : Summable fun j => R.g j (i^2 • a.1)) :
    i^2 • a.2 + ((∑' j, R.g j (i^2 • a.1) : ℝ) : Torus) = halfTurn := by
  have ht := h.hasSum.tendsto_sum_nat
  have hc : Continuous fun x : ℝ => i^2 • a.2 + (x : Torus) :=
    continuous_const.add (AddCircle.continuous_mk' _)
  refine tendsto_nhds_unique ((hc.tendsto _).comp ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)).eventually
    (eventually_gt_atTop i)] with j hj
  simp only [Function.comp_apply,R.partial_eq]
  exact (R.value j i hi hj).symm

end Katznelson.Square
end
