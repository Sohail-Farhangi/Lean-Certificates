module

public import PCoeff.LineageFinish
public import PCoeff.PlantPatch
public import PCoeff.PlantStability
public import PCoeff.TapeLimits

/-! # The continuous chart of a symbolic limiting record -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
variable (U : Atlas n)

open PMix.Fixed PMix.Fixed.Tape PMix.Fixed.Beds
variable {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}


def bundles (v : U.Cell) := U.label ∘ v.2.2.2
def history (v : U.Cell) := unroll (U.bundles v)
def chart (v : U.Cell) := U.ch.spot (U.history v) 0

theorem bundles_limit {Ω : Type*} {F : Filter Ω} {Z : Ω → U.Cell} {v : U.Cell}
    (h : Tendsto Z F (𝓝 v)) (i : ℤ) : ∀ᶠ j in F, U.bundles (Z j) i = U.bundles v i := by
  have hi := tendsto_pi_nhds.mp h.snd_nhds.snd_nhds.snd_nhds i
  filter_upwards [hi.eventually (isOpen_discrete {v.2.2.2 i} |>.mem_nhds (mem_singleton _))]
    with j hj
  exact congrArg U.label (show (Z j).2.2.2 i = v.2.2.2 i from hj)

theorem cont_w : Continuous fun v ↦ (U.chart v).w := by
  refine continuous_iff_continuousAt.mpr fun v ↦ ?_
  exact future_cont U.ch.cut (unroll_stable (U.bundles v)
    (Z := U.bundles) (U.bundles_limit (show Tendsto id (𝓝 v) (𝓝 v) from tendsto_id))) 0

theorem cont_z : Continuous fun v ↦ (U.chart v).z := by
  refine continuous_iff_continuousAt.mpr fun v ↦ ?_
  exact past_cont U.ch.cut U.ch.standard (unroll_stable (U.bundles v)
    (Z := U.bundles) (U.bundles_limit (show Tendsto id (𝓝 v) (𝓝 v) from tendsto_id))) 0

theorem name_zero (u : U.states ω) : u.val.2.2.1 = u.val.2.2.2 0 := by
  have h : IsClosed {v : U.Cell | v.2.2.1 = v.2.2.2 0} := isClosed_eq (by fun_prop) (by fun_prop)
  exact h.mem_of_mapClusterPt (show MapClusterPt u.val atTop (U.cell ω) from u.property)
    (Eventually.of_forall fun b ↦ by simp [cell])

end Atlas

end PMix.Lineage
