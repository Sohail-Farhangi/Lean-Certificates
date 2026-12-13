module

public import Szemeredi.MomentsTraceRecovery
public import Szemeredi.GraphMinimum
public import Szemeredi.GraphLabel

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


/-! ## Projection of the graph law and evaluation at a trace -/

theorem pull_comp {ν : Measure X} {ξ : Measure Y} {f : X → Y}
    (hw : MeasurePreserving W μ ν) (hf : MeasurePreserving f ν ξ)
    (x : H ξ) : pull hw (pull hf x) = pull (hf.comp hw) x := by
  apply Lp.ext
  exact ((pull_ae hw _).trans
    (hw.quasiMeasurePreserving.ae_eq_comp (pull_ae hf _))).trans (pull_ae (hf.comp hw) _).symm

variable {J : Joining τ ρ}
  (hw : MeasurePreserving W μ (τ : Measure X)) (hv : MeasurePreserving V μ (ρ : Measure X))
  (hj : MeasurePreserving (fun z => (W z, V z)) μ (J.law : Measure (X × X)))

include hj in
theorem collapse_graph (f : Hilb ρ) :
    collapse hw (pull hv f) = J.op f := by
  apply ext_inner_left ℝ
  intro a
  rw [J.pairing, real_inner_comm _ a, inner_collapse, real_inner_comm _ (pull hv f),
    ← (pull hj).inner_map_map]
  change ⟪pull hw a, pull hv f⟫ =
    ⟪pull hj (pull J.input a), pull hj (pull J.output f)⟫
  rw [pull_comp, pull_comp]

include hj in
theorem project_graph (f : Hilb ρ) :
    Q hw.measurable.comap_le (pull hv f) = pull hw (J.op f) := by
  rw [← collapse_graph hw hv hj, pull_collapse]

variable
  (hD : Measurable D) (hd : Measurable d) (ht : D ∘ V =ᵐ[μ] d ∘ W)

def projects (J : Joining τ ρ) (hD : Measurable D) : Prop :=
  J.op = J.op.comp (Q hD.comap_le)

include hj ht hd in
theorem evaluated (hp : projects J hD) (f : Hilb ρ) :
    ∃ k : Z → ℝ, Measurable k ∧
      (Q hD.comap_le f : X → ℝ) =ᵐ[(ρ : Measure X)] k ∘ D ∧
      (Q hw.measurable.comap_le (pull hv f) : Ω → ℝ) =ᵐ[μ] k ∘ d ∘ W := by
  have hmp : MeasurePreserving D (ρ : Measure X) ((ρ : Measure X).map D) := ⟨hD, rfl⟩
  let k := collapse hmp f
  have hk := (Lp.stronglyMeasurable k).measurable
  have hq : (Q hD.comap_le f : X → ℝ) =ᵐ[(ρ : Measure X)] k ∘ D := by
    rw [← pull_collapse hmp]
    exact pull_ae hmp _
  have he : (pull hv (Q hD.comap_le f) : Ω → ℝ) =ᵐ[μ] k ∘ d ∘ W :=
    ((pull_ae hv _).trans (hv.quasiMeasurePreserving.ae_eq_comp hq)).trans
      (ht.mono fun _ e => congrArg k e)
  refine ⟨k, hk, hq, ?_⟩
  have hm : AEStronglyMeasurable[mx.comap W] (pull hv (Q hD.comap_le f)) μ :=
    ⟨k ∘ d ∘ W, (hk.comp (hd.comp (comap_measurable W))).stronglyMeasurable, he⟩
  have hjf : J.op f = J.op (Q hD.comap_le f) := DFunLike.congr_fun hp f
  rw [project_graph hw hv hj, hjf, ← project_graph hw hv hj, Q_fix _ hm]
  exact he

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
  (hu : MeasurePreserving U π (ρ : Measure X))

include hj ht hd hw hv in
theorem entrance_moment (hp : projects J hD) {S : Set X} (hs : MeasurableSet S) :
    ∃ k : Z → ℝ, Measurable k ∧
      (ρ : Measure X)[S.indicator (1 : X → ℝ) | mz.comap D] =ᵐ[(ρ : Measure X)] k ∘ D ∧
      μ[(V ⁻¹' S).indicator (1 : Ω → ℝ) | mx.comap W] =ᵐ[μ] k ∘ d ∘ W := by
  obtain ⟨k, hk, he, he'⟩ := evaluated hw hv hj hD hd ht hp (ind (ρ : Measure X) hs 1)
  rw [pull_ind] at he'
  exact ⟨k, hk, ((Q_ae hD.comap_le _).trans (condExp_congr_ae (ind_ae _ _))).symm.trans he,
    ((Q_ae hw.measurable.comap_le _).trans (condExp_congr_ae (ind_ae _ _))).symm.trans he'⟩

theorem same_field {Ω₀ : Type*} {L N : MeasurableSpace Ω₀} [m : MeasurableSpace Ω₀]
    {μ : Measure Ω₀} {hL : L ≤ m} {hN : N ≤ m}
    (he : L = N) : (Q hL : H μ →L[ℝ] H μ) = Q hN := by
  subst N
  rfl

include hj ht hd in
theorem punctured_moment (hp : projects J hD) {hA : Measurable A} {hB : Measurable B}
    {S : Set Y} {hs : MeasurableSet S} (hm : Moment hw.measurable hv hu hA hB hs) :
    ∃ k : Z → ℝ, Measurable k ∧
      π[(A ⁻¹' S).indicator (1 : Ω' → ℝ) | mz.comap (D ∘ U)] =ᵐ[π] k ∘ D ∘ U ∧
      μ[(B ⁻¹' S).indicator (1 : Ω → ℝ) | mx.comap W] =ᵐ[μ] k ∘ d ∘ W := by
  obtain ⟨f, ha, hb⟩ := hm
  obtain ⟨k, hk, he, he'⟩ := evaluated hw hv hj hD hd ht hp f
  have h0 : mz.comap (D ∘ U) ≤ mx.comap U :=
    comap_le_comap_of_eq_comp D hD rfl
  have hq : Q (hD.comp hu.measurable).comap_le (ind π (hs.preimage hA) 1) =
      pull hu (Q hD.comap_le f) := by
    rw [← Q_tower _ hu.measurable.comap_le h0, ha]
    have heq := same_field (μ := π) (hL := (hD.comp hu.measurable).comap_le)
      (hN := (comap_mono hD.comap_le).trans hu.measurable.comap_le) comap_comp.symm
    rw [heq]
    exact pull_cond hu hD.comap_le f
  refine ⟨k, hk, ?_, ?_⟩
  · refine ((Q_ae (hD.comp hu.measurable).comap_le (ind π (hs.preimage hA) 1)).trans
      (condExp_congr_ae (ind_ae _ _))).symm.trans ?_
    rw [hq]
    exact (pull_ae hu _).trans (hu.quasiMeasurePreserving.ae_eq_comp he)
  · rw [← hb, Q_fix _ (Q_base _ _)] at he'
    exact ((Q_ae hw.measurable.comap_le _).trans (condExp_congr_ae (ind_ae _ _))).symm.trans he'

end Szemeredi.Moments.Trace
