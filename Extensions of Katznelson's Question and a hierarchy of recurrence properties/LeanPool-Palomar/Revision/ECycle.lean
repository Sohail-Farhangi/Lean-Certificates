module
public import Revision.EThin

/-! The finite clock and the literal product action. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal



open Lifting
variable (m : ℕ) [NeZero m]

scoped instance clockSpace : MeasurableSpace (ZMod m) := ⊤
scoped instance clockMeas : MeasurableSingletonClass (ZMod m) := ⟨fun _ => trivial⟩

def uniform : Measure (ZMod m) := (m:ℝ≥0∞)⁻¹ • Measure.count

instance uniform_prob : IsProbabilityMeasure (uniform m) := by
  constructor
  unfold uniform
  rw [Measure.smul_apply,smul_eq_mul,Measure.count_univ,ENat.card_eq_coe_fintype_card,
      ZMod.card,ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne m) (by finiteness)

omit [NeZero m] in
theorem uniform_single (x : ZMod m) : (uniform m).real {x} = (m:ℝ)⁻¹ := by
  rw [measureReal_def,uniform,Measure.smul_apply,smul_eq_mul,Measure.count_singleton,
    mul_one,ENNReal.toReal_inv,ENNReal.toReal_natCast]

def clock (Z : Process) : Process where
  Y := Z.Y × ZMod m
  meas := inferInstance
  μ := Z.μ.prod (uniform m)
  prob := inferInstance
  R j := Prod.map (Z.R j) (fun b => (j : ZMod m) + b)
  zero x := Prod.ext (Z.zero _) (by simp)
  add i j x := Prod.ext (Z.add _ _ _) (by simp [add_assoc])
  mp j := (Z.mp j).prod ((measurePreserving_add_left Measure.count (j : ZMod m)).smul_measure _)

end Katznelson.TailBound
end
