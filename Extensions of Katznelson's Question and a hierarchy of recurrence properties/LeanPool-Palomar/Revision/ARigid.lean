module
public import Revision.APowers
public import Revision.AParticipate
public import Revision.AHits

/-! Uniform rigidity along the windows descends through compact covers; nonergodic covers are allowed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {Z P : Plane} {K : Type} [Group K] [MetricSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {ν : Measure K}
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
namespace Bundle
variable (p : Bundle Z P ν) (x : P.H)

theorem resolves {V : Times} (hv : Hits V) (he : Z.ergodic) (hr : Resolves V Z)
    (p : Bundle Z P ν) : Resolves V P := by
  intro f hf
  obtain ⟨g,hg⟩ := p.together f he (p.by_one f hr hf)
  obtain ⟨n,hn,ht⟩ := hv g
  obtain ⟨ψ,hψ,hh⟩ := p.take_array f (n:=fun i => b (n i)) (hf _ hn)
  have hz : ∀ᵐ z ∂Z.μ, p.field f z (b 1) = p.field f z 0 := by
    filter_upwards [hg,hh] with z ha hb
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp hb (b 1))
      (rotate_limit ha (n:=n ∘ ψ) (ht.comp hψ.tendsto_atTop))
  apply dist_eq_zero.mp
  have hn : dist (P.U (b 1) f) f ^ 2 = 0 := by
    rw [← p.cost f]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz] with z h using (by simp [h])
  exact sq_eq_zero_iff.mp hn

end Bundle

end Katznelson.Lifting.Averaging
end
