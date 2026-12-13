module

public import Szemeredi.AppendixBalance
public import Szemeredi.AppendixBins

/-! # A witness on a common product space for every finite partite graph -/
@[expose] public section
noncomputable section
open Set MeasureTheory MeasurableSpace ProbabilityTheory Szemeredi.Seeds
open scoped BigOperators ENNReal
namespace Szemeredi.Simplex

variable {k n : ℕ}

abbrev off (i : Fin (k+1)) : Set (Fin (k+1)) := {j | j ≠ i}

theorem Bins.resample (B : Bins n) {W : (Fin (k+1) → Fin n) → ℝ}
    (h : ∀ i x, (𝔼 v, W (Function.update x i v)) = 1)
    (i : Fin (k+1)) (x : Cube k) :
    (∫ y, W (B.draw (Independent.cut (off i) (x,y))) ∂uniforms k) = 1 := by
  let g v := W (Function.update (B.draw x) i v)
  let f (u : unitInterval) := g (B.b u)
  have hm : Measurable f := (measurable_of_finite g).comp B.meas
  have he (y : Cube k) :
      B.draw (Independent.cut (off i) (x,y)) = Function.update (B.draw x) i (B.b (y i)) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [draw,Independent.cut,off]
    simp [draw,Independent.cut,off,hj]
  simp_rw [he]
  have hp := measurePreserving_eval (fun _ : Fin (k+1) => (volume : Measure unitInterval)) i
  change (∫ y, f (Function.eval i y) ∂uniforms k) = _
  rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable,hp.map_eq]
  exact (finite_integral B.meas (fun t => by rw [Fintype.card_fin,B.mass]) g).trans (h i _)

theorem Bins.weighted_face (B : Bins n) {W : (Fin (k+1) → Fin n) → ℝ}
    (h : ∀ i x, (𝔼 v, W (Function.update x i v)) = 1)
    (i : Fin (k+1)) (E : Set (Cube k)) (hE : MeasurableSet[localField (factor k) (off i)] E) :
    (∫ x in E, W (B.draw x) ∂uniforms k) = (uniforms k).real E := by
  let g (x : Cube k) := W (B.draw x)
  have hm := localField_le (factor k) Independent.factor_le (off i) E hE
  have hg : Integrable (E.indicator g) (uniforms k) :=
    (finite_integrable B.measurable_draw W).indicator hm
  have hp := Independent.cut_mp (uniforms_indep k) (off i)
  change (∫ x in E, g x ∂uniforms k) = _
  have hg' : Measurable (E.indicator g) := ((measurable_of_finite W).comp
    B.measurable_draw).indicator hm
  have he : (∫ z, E.indicator g (Independent.cut (off i) z) ∂(uniforms k).prod (uniforms k)) =
      ∫ x, E.indicator g x ∂uniforms k := by
    rw [← integral_map hp.measurable.aemeasurable hg'.aestronglyMeasurable,hp.map_eq]
  rw [← integral_indicator hm,← he,integral_prod (fun z =>
    E.indicator g (Independent.cut (off i) z)) ((hp.integrable_comp
    hg'.aestronglyMeasurable).mpr hg),← integral_indicator_one hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ E
  · have hx' (y : Cube k) := (Independent.cut_fixed _ E hE x y).mpr hx
    simp only [indicator_of_mem (hx' _),indicator_of_mem hx,Pi.one_apply]
    exact B.resample h i x
  have hx' (y : Cube k) := mt (Independent.cut_fixed _ E hE x y).mp hx
  simp [hx,hx']

def Bins.weight (B : Bins n) (W : (Fin (k+1) → Fin n) → ℝ) : Measure (Cube k) :=
  (uniforms k).withDensity (fun x => ENNReal.ofReal (W (B.draw x)))

theorem Bins.weight_apply (B : Bins n) {W : (Fin (k+1) → Fin n) → ℝ} (hn : ∀ x, 0 ≤ W x)
    {E : Set (Cube k)} (hE : MeasurableSet E) :
    B.weight W E = ENNReal.ofReal (∫ x in E, W (B.draw x) ∂uniforms k) := by
  rw [weight,withDensity_apply _ hE,ofReal_integral_eq_lintegral_ofReal
    ((finite_integrable B.measurable_draw W).integrableOn)
    (Filter.Eventually.of_forall fun _ => hn _)]

variable (H : Graph k) (B : Bins H.n)

def edgeEvent (i : Fin (k+1)) : Set (Cube k) :=
  {x | face H (B.draw x) i ∈ H.edges}

theorem edgeEvent_meas (i : Fin (k+1)) :
    MeasurableSet[localField (factor k) (off i)] (edgeEvent H B i) := by
  have h : Measurable[localField (factor k) (off i)]
      (fun x : Cube k => fun j => B.b (x (i.succAbove j))) := by
    let _ : MeasurableSpace (Cube k) := localField (factor k) (off i)
    refine Measurable.of_eval fun j => B.meas.comp ?_
    exact Measurable.of_comap_le (le_localField (factor k)
      (show i.succAbove j ∈ off i from i.succAbove_ne j))
  exact h (show MeasurableSet {v : Fin k → Fin H.n | (i,v) ∈ H.edges} from
    (Set.to_countable _).measurableSet)

theorem all_edges : (⋂ i, edgeEvent H B i) = {x | B.draw x ∈ simplices H} := by
  ext x
  simp [edgeEvent,simplices]

theorem weighted_model :
    ∃ (E : Fin (k+1) → Set (Cube k)) (ν : ProbabilityMeasure (Cube k)),
      (∀ i, MeasurableSet[localField (factor k) (off i)] (E i)) ∧
      (∀ i D, MeasurableSet[localField (factor k) (off i)] D →
         (ν : Measure _) D = uniforms k D) ∧
      (uniforms k).real (⋂ i, E i) = t H ∧
      d H / ((k:ℝ)+1) / 2^(k+1) ≤ (ν : Measure _).real (⋂ i, E i) := by
  obtain ⟨W,hn,h,hb⟩ := balanced_witness H
  obtain ⟨B⟩ := bins_exists H.n H.hn
  have he (i : Fin (k+1)) (D : Set (Cube k)) (hD : MeasurableSet[localField (factor k) (off i)] D) :
      B.weight W D = uniforms k D := by
    rw [B.weight_apply hn (localField_le _ Independent.factor_le _ _ hD),
      B.weighted_face h i D hD,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hν : IsProbabilityMeasure (B.weight W) := ⟨(he 0 _ .univ).trans measure_univ⟩
  refine ⟨edgeEvent H B,⟨B.weight W,hν⟩,edgeEvent_meas H B,he,?_⟩
  have hm : MeasurableSet {x | B.draw x ∈ simplices H} :=
    B.measurable_draw ((Set.to_countable _).measurableSet)
  rw [all_edges]
  constructor
  · rw [← integral_indicator_one hm,t_eq_expect,
      ← B.integral_draw (fun x : Tuple H => flag (x ∈ simplices H))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      by_cases hx : B.draw x ∈ simplices H <;> simp [flag,hx])
  change _ ≤ (B.weight W {x | B.draw x ∈ simplices H}).toReal
  rw [B.weight_apply hn hm,ENNReal.toReal_ofReal (integral_nonneg (fun _ => hn _)),
    ← integral_indicator hm]
  refine hb.trans ?_
  rw [← B.integral_draw (fun x : Tuple H => W x * flag (x ∈ simplices H))]
  exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => by
    by_cases hx : B.draw x ∈ simplices H <;> simp [flag,hx]))

end Szemeredi.Simplex
