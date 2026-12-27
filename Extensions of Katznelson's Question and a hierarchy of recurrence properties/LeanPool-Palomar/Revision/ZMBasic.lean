module
public import Revision.ZMGerm

/-! Measurable bounded representatives for the almost-everywhere real algebra. -/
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
def rep (x : B μ) : Ω → ℝ := x.property.choose

theorem meas (x : B μ) : Measurable x.rep := x.property.choose_spec.1
theorem bound (x : B μ) : ∃ c : ℝ, ∀ a, ‖x.rep a‖ ≤ c := x.property.choose_spec.2.1
theorem out (x : B μ) : (x.rep : (ae μ).Germ ℝ) = x.val := x.property.choose_spec.2.2

theorem follows (x : B μ) {f : Ω → ℝ} (h : (f : (ae μ).Germ ℝ) = x.val) :
    x.rep =ᵐ[μ] f := Germ.coe_eq.mp (x.out.trans h.symm)
theorem ext {x y : B μ} (h : x.rep =ᵐ[μ] y.rep) : x = y :=
  Subtype.ext (x.out.symm.trans ((Germ.coe_eq.mpr h).trans y.out))
theorem mul (x y : B μ) : (x*y).rep =ᵐ[μ] fun a => x.rep a*y.rep a :=
  follows _ ((Germ.coe_mul x.rep y.rep).trans (by rw [x.out,y.out]; rfl))
theorem add (x y : B μ) : (x+y).rep =ᵐ[μ] fun a => x.rep a+y.rep a :=
  follows _ ((Germ.coe_add x.rep y.rep).trans (by rw [x.out,y.out]; rfl))
theorem sub (x y : B μ) : (x-y).rep =ᵐ[μ] fun a => x.rep a-y.rep a :=
  follows _ ((Germ.coe_sub x.rep y.rep).trans (by rw [x.out,y.out]; rfl))
theorem smul (c : ℝ) (x : B μ) : (c • x).rep =ᵐ[μ] fun a => c*x.rep a :=
  follows _ (by
    change (↑(((fun _ : Ω => c) * x.rep) : Ω → ℝ) : (ae μ).Germ ℝ) = _
    rw [Germ.coe_mul,x.out,Algebra.smul_def]
    rfl)
theorem const (μ : Measure Ω) (c : ℝ) :
    (algebraMap ℝ (B μ) c).rep =ᵐ[μ] fun _ => c := follows _ rfl
theorem one (μ : Measure Ω) : (1 : B μ).rep =ᵐ[μ] fun _ => 1 := follows _ rfl
theorem zero (μ : Measure Ω) : (0 : B μ).rep =ᵐ[μ] fun _ => 0 := follows _ rfl
end B
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
