module
public import Revision.ZMPContract
public import Revision.ZMPProduct

/-! Conditional Gram entries of a quiet orbit are fixed by the vertical shift. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable {P : Plane} {V : Times}
variable {Y : Base (B.state P.μ)} {H : Acts (B P.μ)} {x y : B P.μ}
variable (hr : ∀ a : Pair, Respect Y (onAlg P a))
theorem quiet_expect (hx : Quiet V P x.vec)
    (hy : ∀ a : Pair, Respect Y (onAlg P a)) : Quiet V P (Y.e x).vec :=
  quiet_project hx (fun z => (Y.tested _ _ (Y.mem z)).symm) (fun n => (hy (b n)).eqv)

include hr in
theorem stationary (h : ∀ x ∈ Y.S, Shields (B.state P.μ) (tests P V) x)
    (hx : Quiet V P x.vec) (a c : Pair) :
    Y.e (onAlg P a x * onAlg P c x) =
      Y.e (onAlg P (a + b 1) x * onAlg P (c + b 1) x) := by
  have ht := quiet_mul (quiet_shift hx a) (quiet_shift hx c)
  have he := fix_base h (hr _) (Y.mem _) (quiet_expect ht hr)
  rw [(hr _).eqv,map_mul,← on_add,← on_add,add_comm (b 1) a,add_comm (b 1) c] at he
  exact he.symm
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
