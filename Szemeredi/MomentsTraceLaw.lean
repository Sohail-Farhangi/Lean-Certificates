module

public import Szemeredi.Moments
public import Szemeredi.Trace

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
namespace Szemeredi.Moments.Trace
open Szemeredi.Graph (Generator Joining)

variable {Ω Ω' X Y : Type*} {L : MeasurableSpace Ω}
  [mo : MeasurableSpace Ω] [mo' : MeasurableSpace Ω']
  [mx : MeasurableSpace X] [my : MeasurableSpace Y]
  {μ : Measure Ω} {π : Measure Ω'} {ρ : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
  {W V : Ω → X} {U : Ω' → X} {A : Ω' → Y} {B : Ω → Y} {C : Set (Set Y)}


/-! ## From conditional moments on a generating class to equality of laws

The two auxiliary experiments may live on different spaces. The input W
need have no absolute continuity with respect to the reference law.
We compare conditional means at W and V only in the witness space. -/

def Auxiliary (hL : L ≤ mo) (hW : Measurable W) (hV : MeasurePreserving V μ ρ) : Prop :=
  ∀ e : H ρ, Q hL (pull hV e) = Q hW.comap_le (pull hV e)

variable (hW : Measurable W) (hV : MeasurePreserving V μ ρ) (hU : MeasurePreserving U π ρ)
  (hA : Measurable A) (hB : Measurable B)

/-- A common conditional moment of the punctured events on the two
experiments. On the reference space it is evaluated at U. On the
witness space it equals the same function evaluated at the output V. -/
def Moment {T : Set Y} (ht : MeasurableSet T) : Prop :=
  ∃ f : H ρ, Q hU.measurable.comap_le (ind π (ht.preimage hA) 1) = pull hU f ∧
    Q hW.comap_le (ind μ (ht.preimage hB) 1) = pull hV f

omit [IsProbabilityMeasure ρ] in
theorem moment_of_functions {T : Set Y} (ht : MeasurableSet T)
    {f : X → ℝ} (hf : MemLp f 2 ρ)
    (ha : π[(A ⁻¹' T).indicator (1 : Ω' → ℝ) | mx.comap U] =ᵐ[π] f ∘ U)
    (hb : μ[(B ⁻¹' T).indicator (1 : Ω → ℝ) | mx.comap W] =ᵐ[μ] f ∘ W)
    (hm : f ∘ W =ᵐ[μ] f ∘ V) : Moment hW hV hU hA hB ht := by
  refine ⟨hf.toLp f, Lp.ext ?_, Lp.ext ?_⟩
  · exact ((Q_ae _ _).trans (condExp_congr_ae (ind_ae _ _))).trans
      (ha.trans (((pull_ae hU _).trans
        (hU.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)).symm))
  · exact ((Q_ae _ _).trans (condExp_congr_ae (ind_ae _ _))).trans
      (hb.trans (hm.trans (((pull_ae hV _).trans
        (hV.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)).symm)))

variable {hW hV hU hA hB} {hL : L ≤ mo}
  (hi : Auxiliary hL hW hV) (hl : Measurable[L] B)

omit [IsProbabilityMeasure ρ] in
include hi hl in
theorem pair {T : Set Y} {ht : MeasurableSet T} (hm : Moment hW hV hU hA hB ht)
    (e : H ρ) :
    ⟪pull hV e, ind μ (ht.preimage hB) 1⟫ = ⟪pull hU e, ind π (ht.preimage hA) 1⟫ := by
  obtain ⟨f, ha, hb⟩ := hm
  rw [← innerQ_of_base hL _ (ind_base (ht.preimage hB) (hl ht) 1), hi,
    innerQ, hb, (pull hV).inner_map_map]
  rw [← Q_fix hU.measurable.comap_le (pull_base hU e), innerQ, ha, (pull hU).inner_map_map]

include hi hl in
theorem rect {T : Set Y} {ht : MeasurableSet T} (hm : Moment hW hV hU hA hB ht)
    {S : Set X} (hs : MeasurableSet S) :
    μ (V ⁻¹' S ∩ B ⁻¹' T) = π (U ⁻¹' S ∩ A ⁻¹' T) := by
  have h := pair hi hl hm (ind ρ hs 1)
  rw [pull_ind, pull_ind, ind_pair, ind_pair] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

variable (hc : Generator C)
    (hm : ∀ T, ∀ ht : T ∈ C, Moment hW hV hU hA hB (hc.meas ht))

include hi hl hm in
theorem punctured_law : μ.map B = π.map A := by
  have h (T) (ht : T ∈ C) : μ.map B T = π.map A T := by
    rw [Measure.map_apply hB (hc.meas ht), Measure.map_apply hA (hc.meas ht)]
    simpa only [preimage_univ, univ_inter] using rect hi hl (hm T ht) MeasurableSet.univ
  exact ext_of_generate_finite C hc.generate hc.pi h (h _ hc.univ_mem)

include hi hl hm in
/-- Equality of all the conditional moments follows from equality on
cylinders. The same reference conditional mean is used in both laws. -/
theorem extend {T : Set Y} (ht : MeasurableSet T) : Moment hW hV hU hA hB ht := by
  have hp : IsProbabilityMeasure (π.map A) := ⟨by simp [Measure.map_apply hA]⟩
  have ha : MeasurePreserving A π (π.map A) := ⟨hA, rfl⟩
  have hb : MeasurePreserving B μ (π.map A) := ⟨hB, punctured_law hi hl hc hm⟩
  let ca := (collapse hU).mkContinuous 1 (fun x => by simpa using collapse_norm hU x)
  have he : (Q hW.comap_le).comp (pull hb).toContinuousLinearMap =
      (pull hV).toContinuousLinearMap.comp (ca.comp (pull ha).toContinuousLinearMap) := by
    apply hc.ext (μ := (⟨π.map A, hp⟩ : ProbabilityMeasure Y))
    intro E hE
    obtain ⟨f, h₁, h₂⟩ := hm E hE
    change Q hW.comap_le (pull hb (ind (π.map A) (hc.meas hE) 1)) =
      pull hV (collapse hU (pull ha (ind (π.map A) (hc.meas hE) 1)))
    rw [pull_ind, pull_ind, h₂]
    apply congrArg (pull hV)
    apply (pull hU).injective
    rw [pull_collapse, h₁]
  refine ⟨collapse hU (ind π (ht.preimage hA) 1), (pull_collapse hU _).symm, ?_⟩
  have h := DFunLike.congr_fun he (ind (π.map A) ht 1)
  change Q hW.comap_le (pull hb (ind (π.map A) ht 1)) =
      pull hV (collapse hU (pull ha (ind (π.map A) ht 1))) at h
  rwa [pull_ind, pull_ind] at h

include hi hl hm in
theorem joint_law :
    μ.map (fun z => (V z, B z)) = π.map (fun z => (U z, A z)) := by
  apply Measure.ext_prod
  intro S T hs ht
  rw [Measure.map_apply (hV.measurable.prodMk hB) (hs.prod ht),
    Measure.map_apply (hU.measurable.prodMk hA) (hs.prod ht)]
  exact rect hi hl (extend hi hl hc hm ht) hs

end Szemeredi.Moments.Trace
