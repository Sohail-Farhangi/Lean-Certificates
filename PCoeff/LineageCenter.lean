module

public import PCoeff.LineageReverse
public import PCoeff.LineageActual
public import PCoeff.LineageUnique
public import PMix.ActualFlowLaw
public import PMix.ActualCenter
public import PMix.DepthCenter
public import PMix.TapeOld

/-! # Central chart and past marginal laws -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
open PMix.Reversal.Atlas.Admitted (pairWith graph_vary)
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}


include A in
theorem flow_record (j k : ℕ) :
    MeasurePreserving (pairWith (actualFlow U ω j k)) (panel U ω j) (seen U ω j k) := by
  have hm : Measurable (pairWith (actualFlow U ω j k)) := measurable_id.prodMk ((A.scan_mp j).measurable.comp
    ((toss_mp (R₀:=U.docket) (U.normalized ω) k).measurable.comp (msource (R₀:=U.docket) (U.scaleAt ω j))))
  have hh : pairWith (actualFlow U ω j k) ∘ (U.stage ω j).scan =ᵐ[μ.prod μ]
      observe U ω j k := by
    filter_upwards [square_full] with p hp
    have he : source U.docket (U.parameter ω) (U.scaleAt ω j) ((U.stage ω j).scan p) = p :=
      (U.stage ω j).source_scan (U.normalized ω) (A.scale_pos j) hp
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
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
open PMix.Reversal.Atlas.Admitted (pairWith graph_vary)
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
    (pairWith (A.flow u t))).map (A.Frame u).snapBack
  have hm : Measurable (pairWith (A.flow u t)) := measurable_id.prodMk (A.flow_meas _ _)
  rw [Measure.map_map hm (A.Frame u).read_meas,Measure.map_map (A.Frame u).mdecode
    (hm.comp (A.Frame u).read_meas)]
  congr 1
  funext p
  simp only [Function.comp_apply,pairWith,A.flow_read]
  exact ((A.Frame u).decode_snap (p,(A.Frame u).V.move t p)).symm

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
open PMix.Reversal.Atlas.Admitted (pairWith)
variable (z : Depth U ω)

structure Centered (t : ℝ) (ρ : CouplingSpace) : Prop where
  pos : 0 < t
  old : (z.frameAt 0).2.map Prod.snd = ρ
  graph : MeasurePreserving (pairWith ((z.C A 0).V.move t)) (z.C A 0).area
    (A.intrinsic (z.state 0) ((z.frameAt 0).2.map Prod.fst))

theorem choose_center {ρ : CouplingSpace}
    (hρ : GraphLimit (exchange U.docket.π (U.docket.strip (U.parameter ω))) ρ) :
    ∃ (z : U.Depth ω) (t : ℝ), z.Centered A t ρ := by
  obtain ⟨w,hw,t,ht,b,k,hk,hc,ho⟩ := A.graph_tape hρ
  let y : U.Depth ω := ⟨w,hw⟩
  have h : y.frameAt 0 = w 0 := by simp [frameAt,y]
  refine ⟨y,t,ht,by rw [h]; exact ho,?_⟩
  rw [← h] at hc
  exact A.center_law (u := y.state 0)
    ht.le hk hc.fst_nhds hc.snd_nhds

end Depth
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

variable {z w : U.Tape} {b k : ℕ → ℕ} {ρ : CouplingSpace}

include A in
theorem Admitted.old_same (hz : z ∈ U.actual ω) (i : ℤ) :
    (z i).2.map Prod.snd = (z 0).2.map Prod.snd := by
  obtain ⟨b,k,_,_,ht⟩ := actual_realize hz
  have h (l : ℤ) : Tendsto
      (fun j ↦ graph (exchange U.docket.π (U.docket.strip (U.parameter ω))) (k j))
      atTop (𝓝 ((z l).2.map Prod.snd)) := by
    have hh : Tendsto (fun j ↦ recordLaw U ω ((b j:ℤ)+l).toNat (k j))
        atTop (𝓝 (z l).2) := (tendsto_pi_nhds.mp ht l).snd_nhds
    simpa only [A.record_old] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh continuous_snd
  exact tendsto_nhds_unique (h i) (h 0)

include A in
theorem Admitted.old_shadow (hz : z ∈ U.actual ω) (hw : w ∈ shadow z) :
    (w 0).2.map Prod.snd = (z 0).2.map Prod.snd := by
  obtain ⟨a,_,ht⟩ := (show MapClusterPt w atTop (past z) from hw).tendsto_subseq
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_pi_nhds.mp ht 0).snd_nhds continuous_snd
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr (fun j ↦ (A.old_same hz
    (0 + -(a j:ℤ))).symm))

end PMix.Lineage.Atlas
end
