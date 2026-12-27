module
public import Revision.ABundle
public import Revision.AProbes
public import Revision.ASections

/-! The base integral of the fiber displacement equals the displacement upstairs. -/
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


omit [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [ν.IsMulLeftInvariant] in
theorem cost (a : Pair) :
    ∫ z, dist (p.field x z a) (p.field x z 0)^2 ∂Z.μ = dist (P.U a x) x ^ 2 := by
  rw [gap (u:=x) (EventuallyEq.refl _ _)]
  have hg : Measurable (fun y => (x (P.S a y) - x y)^2) := by
    have hx := (Lp.stronglyMeasurable x).measurable
    exact ((hx.comp (P.mp a).measurable).sub hx).pow_const 2
  refine (sq_sections ν (p.obs_m x a) (p.obs_m x 0) (p.obs_l x a) (p.obs_l x 0)).trans ?_
  simp only [obs,P.zero]
  exact (integral_map p.mp.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (congrArg (fun ρ : Measure P.X => ∫ y, (x (P.S a y) - x y)^2 ∂ρ) p.mp.map_eq)

omit [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [ν.IsMulLeftInvariant] in
theorem cost_fin (a : Pair) : Integrable
    (fun z => dist (p.field x z a) (p.field x z 0)^2) Z.μ := by
  have hf := (memLp_two_iff_integrable_sq
    ((p.obs_m x a).sub (p.obs_m x 0)).aestronglyMeasurable).mp
    ((p.obs_l x a).sub (p.obs_l x 0))
  apply hf.integral_prod_left.congr
  filter_upwards [p.field_ae x a,p.field_ae x 0] with z h h'
  exact (formula h h').symm

omit [ν.IsMulLeftInvariant] [IsTopologicalGroup K] in
theorem cluster {n : ℕ → Pair} (ht : Tendsto (fun i => P.U (n i) x) atTop (𝓝 x)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ z ∂Z.μ,
      Tendsto (fun i => p.field x z (n (ψ i))) atTop (𝓝 (p.field x z 0)) := by
  apply closer (μ:=Z.μ) (f:=fun i z => p.field x z (n i)) (g:=fun z => p.field x z 0)
  · intro i
    exact ((measurable_pi_apply _).comp (p.field_m x)).dist
      ((measurable_pi_apply _).comp (p.field_m x))
  · exact fun i => p.cost_fin x _
  simp_rw [p.cost x]
  simpa only [dist_self,zero_pow (by decide : 2 ≠ 0)] using
    (ht.dist (tendsto_const_nhds (x:=x))).pow 2

end Bundle

end Katznelson.Lifting.Averaging
end
