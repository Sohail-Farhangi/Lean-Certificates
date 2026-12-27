module

public import Szemeredi.MomentsTraceLift
public import Szemeredi.MomentsTraceEquiv
public import Szemeredi.MomentsKernels

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
namespace Szemeredi.Moments.Trace
open Szemeredi.Graph (Generator Joining)


open Szemeredi.Graph (Hilb Motion)
variable {Ω Ω' X Y Z : Type*}
  [mo : MeasurableSpace Ω] [mo' : MeasurableSpace Ω']
  [mx : MeasurableSpace X] [my : MeasurableSpace Y] [mz : MeasurableSpace Z]
  {μ : Measure Ω} {π : Measure Ω'} {τ ρ : ProbabilityMeasure X}
  {W V : Ω → X} {U : Ω' → X} {A : Ω' → Y} {B : Ω → Y}
  {D d : X → Z}


/-! ## Entrance at the witness

All conditional laws in this statement are equalities of kernels with
respect to the law of W. The trace is also the value recovered from
the punctured labels, which gives equivariance via Trace.equivariant. -/

open ProbabilityTheory TopologicalSpace
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure π] [StandardBorelSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  {C : Set (Set Y)}

structure Conclusion (μ : Measure Ω) (π : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (τ ρ : ProbabilityMeasure X)
    (W V : Ω → X) (U : Ω' → X) (B : Ω → Y) (A : Ω' → Y) (D d : X → Z) : Prop where
  meas : Measurable d
  value : D ∘ V =ᵐ[μ] d ∘ W
  law : (τ : Measure X).map d = (ρ : Measure X).map D
  joint : μ.map (fun z => (V z, B z)) = π.map (fun z => (U z, A z))
  recovery : ∃ r : Y → Z, Measurable r ∧ D ∘ U =ᵐ[π] r ∘ A ∧ d ∘ W =ᵐ[μ] r ∘ B
  origin : condDistrib V W μ =ᵐ[(τ : Measure X)] (condDistrib id D (ρ : Measure X)) ∘ d
  puncture : condDistrib B W μ =ᵐ[(τ : Measure X)] (condDistrib A (D ∘ U) π) ∘ d

theorem trace {J : Joining τ ρ}
    (hw : MeasurePreserving W μ (τ : Measure X)) (hv : MeasurePreserving V μ (ρ : Measure X))
    (hj : MeasurePreserving (fun z => (W z, V z)) μ (J.law : Measure (X × X)))
    (hu : MeasurePreserving U π (ρ : Measure X)) (ha : Measurable A) (hb : Measurable B)
    (hc : Generator C) (hi : ∀ T ∈ C, LocalAuxiliary hw.measurable hv (B ⁻¹' T))
    (hm : ∀ T, ∀ ht : T ∈ C, Moment hw.measurable hv hu ha hb (hc.meas ht))
    (hD : Measurable D) (hp : projects J hD) (hr : Determined π A (D ∘ U)) :
    ∃ d, Conclusion μ π τ ρ W V U B A D d := by
  have hi' := auxiliary_local hb hc hi
  have hl : Measurable[MeasurableSpace.comap (fun t => (W t, B t)) Prod.instMeasurableSpace] B :=
    observed_pair
  obtain ⟨d, hd, ht⟩ := trace_exists hi' hl hc hm hD hr
  have hjoint := joint_law hi' hl hc hm
  obtain ⟨r, hr, he⟩ := hr
  have he' := transfer_recovery hu.measurable hv.measurable ha hb hD hjoint hr he
  have hlaw := trace_law hv hD ht
  rw [← Measure.map_map hd hw.measurable, hw.map_eq] at hlaw
  exact ⟨d, hd, ht, hlaw, hjoint, ⟨r, hr, he, ht.symm.trans he'⟩,
    entrance hw hv hj hD hd ht hp,
    punctured_entrance hw hv hj hD hd ht hu ha hb hp (fun _ hs => extend hi' hl hc hm hs)⟩

attribute [local instance] Ultrafilter.semigroup

variable {M : Type*} [Semigroup M] [TopologicalSpace X] [BorelSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [CompactSpace X]
  {q : Ultrafilter M} {F : Motion M X}
  (hw : F.Proper τ) (hr : F.Proper ρ)
  (hs : F.Sends τ ρ q) (ht : F.Sends ρ ρ q) (hq : q * q = q)

omit [Nonempty X] [StandardBorelSpace Z] in
include hq in
theorem projects_motion (hD : Measurable[(hr.join ht).factor] D)
    (hl : Measurable[mz.comap D] (hr.join ht).label) :
    projects (hw.join hs) (hD.mono (hr.join ht).factor_le le_rfl) := by
  have he := hw.invariant hr ht hs hq
  rw [(hr.join ht).label_projection hD.comap_le hl] at he
  exact he

include hw hr hs ht hq in
theorem graph_trace
    (hj : MeasurePreserving (fun z => (W z, V z)) μ
      (Szemeredi.Graph.limit q (F.graph τ) : Measure (X × X)))
    (hu : MeasurePreserving U π (ρ : Measure X)) (ha : Measurable A) (hb : Measurable B)
    (hc : Generator C)
    (hi : ∀ T ∈ C, LocalAuxiliary (((hw.join hs).input.comp hj).measurable)
      ((hw.join hs).output.comp hj) (B ⁻¹' T))
    (hm : ∀ T, ∀ h : T ∈ C, Moment (((hw.join hs).input.comp hj).measurable)
      ((hw.join hs).output.comp hj) hu ha hb (hc.meas h))
    (hD : Measurable[(hr.join ht).factor] D)
    (hl : Measurable[mz.comap D] (hr.join ht).label)
    (ho : Determined π A (D ∘ U)) :
    ∃ d, Conclusion μ π τ ρ W V U B A D d := by
  exact trace ((hw.join hs).input.comp hj) ((hw.join hs).output.comp hj)
    (J := hw.join hs) hj hu ha hb hc hi hm (hD.mono (hr.join ht).factor_le le_rfl)
    (projects_motion hw hr hs ht hq hD hl) ho

end Szemeredi.Moments.Trace
