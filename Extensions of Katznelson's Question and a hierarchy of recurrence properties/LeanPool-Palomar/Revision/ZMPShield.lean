module
public import Revision.ZMPFix
public import Revision.ZMPEliminate

/-! The stationary letter test at the origin. -/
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
variable (L : Tile Y H)
variable (inc : ∀ a : Pair, onAlg P a ∈ H) (hr : ∀ a : Pair, Respect Y (onAlg P a))
include inc hr in
theorem shield_letter (hv : Windows V) (he : P.ergodic)
    (h : ∀ y ∈ Y.S, Shields (B.state P.μ) (tests P V) y)
    (x : B P.μ) (hx : Letter Y H x) : Shields (B.state P.μ) (tests P V) x := by
  obtain ⟨U,hu⟩ := hx
  rintro _ ⟨y,hy,rfl⟩
  have hp (z : B P.μ) : (B.state P.μ).m (U.op z * U.op z) =
      (B.state P.μ).m (z * U.op z) := U.pair _ _ (U.mem _)
  have hh := quiet_project hy hp (fun n y => (U.local_op.2 _ (inc (b n)) y).symm)
  have ht := fixed_letter U inc hr hv he h (U.mem _) hh
  rw [← U.fixed.mpr hu,U.symm,map_sub,U.local_op.2 _ (inc _),ht,sub_self,mul_zero,map_zero]
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
