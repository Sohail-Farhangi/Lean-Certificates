module
public import Revision.TMotion

/-! Uniform control at a fixed motion also controls its inverse. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull.Motion
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion


variable {X : Type} [MetricSpace X] [CompactSpace X]

theorem control {g : Motion X} {U : Set (Motion X)} (hu : U ∈ 𝓝 g) :
    ∃ ε > (0:ℝ), ∀ f : Motion X, (∀ x, dist (f.home x) (g.home x) < ε) → f ∈ U := by
  rw [emb.toIsInducing.nhds_eq_comap] at hu
  obtain ⟨V,hv,hs⟩ := hu
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨η,hη,he⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.home.symm.continuous) (δ/2) (half_pos hδ)
  refine ⟨min (δ/2) η,by positivity,fun f hf => hs (hd ?_)⟩
  apply lt_of_le_of_lt _ (half_lt_self hδ)
  rw [Prod.dist_eq]
  refine max_le ((ContinuousMap.dist_le (half_pos hδ).le).mpr
    (fun x => (hf x).le.trans (min_le_left _ _))) ?_
  apply (ContinuousMap.dist_le (half_pos hδ).le).mpr
  intro x
  have h := he ((hf (f.home.symm x)).trans_le (min_le_right _ _))
  rw [Homeomorph.apply_symm_apply,Homeomorph.symm_apply_apply,dist_comm] at h
  exact h.le

omit [CompactSpace X] in
theorem front_cont : Continuous (front (Y := X)) := emb.continuous.fst

end Katznelson.Hull.Motion
end
