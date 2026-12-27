module
public import Revision.UWValue

/-! The compact operator intertwines the action, hence every eigenspace is invariant. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Spectral
open TopologicalSpace InnerProductSpace Module
open scoped ENNReal RealInnerProductSpace

variable {K E : Type} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Action K E)

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [CompleteSpace E]

namespace Action

def avg (v : E) := S μ (fun k => P.A k v)

theorem commutes (v x : E) (g : K) :
    P.avg μ v (P.A g x) = P.A g (P.avg μ v x) := by
  let f (z : E) (k : K) := ⟪P.A k v,z⟫ • P.A k v
  have hi : Integrable (f x) μ := (((P.cont v).inner continuous_const).smul
    (P.cont v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold avg
  rw [eval_S μ _ (P.cont v),eval_S μ _ (P.cont v)]
  change (∫ k, f (P.A g x) k ∂μ) = (P.A g).toContinuousLinearMap (∫ k, f x k ∂μ)
  rw [← integral_mul_left_eq_self (f (P.A g x)) g,
    ← (P.A g).toContinuousLinearMap.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with k
  change ⟪P.A (g*k) v,P.A g x⟫ • P.A (g*k) v = P.A g (⟪P.A k v,x⟫ • P.A k v)
  rw [P.mul,LinearIsometry.inner_map_map,map_smul]

def space (v : E) (r : ℝ) := Module.End.eigenspace (P.avg μ v).toLinearMap r

theorem inv_space {v x : E} {r : ℝ} (hx : x ∈ P.space μ v r) (g : K) :
    P.A g x ∈ P.space μ v r := by
  have hh : P.avg μ v x = r • x := Module.End.mem_eigenspace_iff.mp hx
  apply Module.End.mem_eigenspace_iff.mpr
  change P.avg μ v (P.A g x) = _
  rw [P.commutes μ v x g,hh,map_smul]

end Action

end Spectral

end Katznelson.Lifting
end
