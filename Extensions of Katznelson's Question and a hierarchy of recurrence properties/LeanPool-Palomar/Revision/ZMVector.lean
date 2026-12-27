module
public import Revision.ZMBound

/-! Bounded functions embed linearly in the real square-integrable functions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
namespace B
variable [IsFiniteMeasure μ]
def vec (x : B μ) := (x.mem 2).toLp x.rep
theorem ae (x : B μ) : (x.vec : Ω → ℝ) =ᵐ[μ] x.rep := (x.mem 2).coeFn_toLp
theorem injective : Injective (vec (μ:=μ)) := by
  intro x y h
  apply ext
  exact x.ae.symm.trans (h.symm ▸ y.ae)

def lin (μ : Measure Ω) [IsFiniteMeasure μ] : B μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := vec
  map_add' x y := by
    apply Lp.ext
    refine (x+y).ae.trans ((x.add y).trans (EventuallyEq.trans ?_ (Lp.coeFn_add x.vec y.vec).symm))
    filter_upwards [x.ae,y.ae] with a ha hb
    rw [Pi.add_apply,ha,hb]
  map_smul' c x := by
    apply Lp.ext
    refine (c • x).ae.trans ((smul c x).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c x.vec).symm))
    filter_upwards [x.ae] with a ha
    rw [Pi.smul_apply,ha,smul_eq_mul]

theorem vec_zero : (0 : B μ).vec = 0 := (lin μ).map_zero

theorem pair (x y : B μ) : ⟪x.vec,y.vec⟫ = ∫ a, (x*y).rep a ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [x.ae, y.ae,x.mul y] with a ha hb hc
  rw [ha,hb,hc,Real.inner_apply,mul_comm]
end B
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
