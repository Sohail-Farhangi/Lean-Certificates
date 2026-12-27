module
public import Revision.AEqual
public import Revision.AAction

/-! Compact extensions for a joint action, and the L² arrays of all translates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

scoped instance two_finite : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

structure Bundle (Z P : Plane) {K : Type} [Group K] [MeasurableSpace K] (ν : Measure K) where
  π : Z.X × K → P.X
  mp : MeasurePreserving π (Z.μ.prod ν) P.μ
  c : Pair → Z.X → K
  eq : ∀ a, ∀ᵐ y ∂Z.μ.prod ν,
    π (Z.S a y.1,c a y.1 * y.2) = P.S a (π y)

variable {Z P : Plane} {K : Type} [Group K] [MetricSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {ν : Measure K}
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
namespace Bundle
variable (p : Bundle Z P ν) (x : P.H)

def obs (a : Pair) (y : Z.X × K) := x (P.S a (p.π y))
def field (z : Z.X) (a : Pair) := slice ν (p.obs x a) z

omit [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
theorem obs_m (a : Pair) : Measurable (p.obs x a) :=
  (Lp.stronglyMeasurable x).measurable.comp ((P.mp a).measurable.comp p.mp.measurable)

omit [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
theorem obs_l (a : Pair) : MemLp (p.obs x a) 2 (Z.μ.prod ν) :=
  (Lp.memLp x).comp_measurePreserving ((P.mp a).comp p.mp)

omit [ν.IsMulLeftInvariant] [IsTopologicalGroup K] in
theorem field_m : Measurable (p.field x) :=
  Measurable.of_eval fun a => meas_slice ν (p.obs_m x a)

omit [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [ν.IsMulLeftInvariant] in
theorem field_ae (a : Pair) :
    ∀ᵐ z ∂Z.μ, p.field x z a =ᵐ[ν] (fun k => x (P.S a (p.π (z,k)))) :=
  ae_slice ν (p.obs_m x a) (p.obs_l x a)

end Bundle

end Katznelson.Lifting.Averaging
end
