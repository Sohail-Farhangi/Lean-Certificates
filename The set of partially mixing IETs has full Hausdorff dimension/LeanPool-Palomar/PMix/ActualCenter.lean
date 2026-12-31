module

public import PMix.ActualFlowLaw
public import PMix.PictureStep

/-! # The central intrinsic pair has graph law -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}

theorem center_law (ht : 0 ≤ t)
    (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 J)) :
    MeasurePreserving (pairWith ((A.Frame u).V.move t)) (A.Frame u).area
      (A.intrinsic u (J.map Prod.fst)) := by
  have he := tendsto_nhds_unique (A.picture_limit hj) (A.flow_law ht hk hb)
  refine ⟨measurable_id.prodMk ((A.Frame u).vertical_meas t),?_⟩
  rw [he,intrinsic]
  change _ = (((A.Frame u).area.map (A.Frame u).read).map
    (pairWith (A.flow u t))).map (A.Frame u).decode
  have hm : Measurable (pairWith (A.flow u t)) := measurable_id.prodMk (A.flow_meas _ _)
  rw [Measure.map_map hm (A.Frame u).read_meas,Measure.map_map (A.Frame u).mdecode
    (hm.comp (A.Frame u).read_meas)]
  congr 1
  funext p
  simp only [Function.comp_apply,pairWith,A.flow_read]
  exact ((A.Frame u).decode_snap (p,(A.Frame u).V.move t p)).symm

end Admitted
end PMix.Reversal.Atlas
