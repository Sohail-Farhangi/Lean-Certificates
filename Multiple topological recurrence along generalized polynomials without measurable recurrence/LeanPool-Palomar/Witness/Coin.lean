module
public import Witness.Dynamics
/-! The two-point fiber with its uniform law. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter
def coin : Measure (ZMod 2) := (2 : ENNReal)⁻¹ • Measure.count

instance coin_prob : IsProbabilityMeasure coin where
  measure_univ := by
    rw [coin,Measure.smul_apply,smul_eq_mul,Measure.count_univ,
        ENat.card_eq_coe_fintype_card,ZMod.card]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

instance coin_inv : coin.IsAddLeftInvariant := by
  unfold coin
  infer_instance

theorem coin_point (a : ZMod 2) : coin.real {a} = 1/2 := by
  rw [measureReal_def,coin,Measure.smul_apply,smul_eq_mul,Measure.count_singleton]
  norm_num

variable {X : Type*} [MeasurableSpace X]

def swap (p : X × ZMod 2) : X × ZMod 2 := (p.1,1+p.2)

omit [MeasurableSpace X] in
theorem swap_twice : Function.Involutive (swap (X := X)) := by
  rintro ⟨x,e⟩
  exact Prod.ext rfl ((show ∀ e : ZMod 2, 1+(1+e)=e by decide) e)

theorem swap_measure (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving swap (μ.prod coin) (μ.prod coin) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_left coin 1)

theorem skew_swap (T : Dyn X) {c : X → ZMod 2} (hc : Measurable c) (p : X × ZMod 2) :
    (skew coin T hc).act step (swap p) = swap ((skew coin T hc).act step p) := by
  simp [skew_step,swap,add_left_comm]

end Witness
