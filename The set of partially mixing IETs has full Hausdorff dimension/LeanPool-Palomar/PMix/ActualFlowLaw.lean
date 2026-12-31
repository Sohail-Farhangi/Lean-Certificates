module

public import PMix.ActualFlow
public import PMix.GraphVary
public import PMix.SeenBoth

/-! # A deterministic graph in the central chart -/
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


include A in
theorem flow_record (j k : ℕ) :
    MeasurePreserving (pairWith (actualFlow U ω j k)) (panel U ω j) (seen U ω j k) := by
  have hm : Measurable (pairWith (actualFlow U ω j k)) := measurable_id.prodMk ((A.scan_mp j).measurable.comp
    ((toss_mp (U.family.normalized ω) k).measurable.comp (msource (U.scaleAt ω j))))
  have hh : pairWith (actualFlow U ω j k) ∘ (U.stage ω j).scan =ᵐ[μ.prod μ]
      observe U ω j k := by
    filter_upwards [square_full] with p hp
    have he : source (U.family.parameter ω) (U.scaleAt ω j) ((U.stage ω j).scan p) = p :=
      (U.stage ω j).source_scan (U.family.normalized ω) (A.scale_pos j) hp
    simp only [Function.comp_apply,pairWith,actualFlow,he,observe]
  refine ⟨hm,?_⟩
  change ((μ.prod μ).map (U.stage ω j).scan).map _ = _
  rw [Measure.map_map hm (A.scan_mp j).measurable,Measure.map_congr hh]
  rfl

theorem flow_law (ht : 0 ≤ t)
    (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop
      (𝓝 ((A.sheet u).map (pairWith (A.flow u t)))) := by
  refine graph_vary (M := fun j ↦ panel U ω (b j))
    (f := fun j ↦ actualFlow U ω (b j) (k j)) (g := A.flow u t)
    (A.panel_limit hb) (fun j ↦ A.flow_record (b j) (k j)) (A.flow_meas u t) ?_
  rw [A.sheet_eq]
  exact A.flow_approach ht hk hb

end Admitted
end PMix.Reversal.Atlas
