module

public import Szemeredi.MomentsGraph
public import Szemeredi.GraphWeak

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-! ## Generating the scalar graph identities from rectangle limits -/

open Set

theorem ind_base {D : Set Ω} (hD : MeasurableSet D)
    (h : MeasurableSet[Y] D) (c : ℝ) : AEStronglyMeasurable[Y] (ind μ hD c) μ :=
  ⟨D.indicator (fun _ => c), stronglyMeasurable_const.indicator h, ind_ae hD _⟩

theorem ind_scale {D : Set Ω} (hD : MeasurableSet D) (c : ℝ) :
    ind μ hD c = c • ind μ hD 1 := by
  apply Lp.ext
  filter_upwards [ind_ae (μ := μ) hD c, ind_ae (μ := μ) hD 1,
    Lp.coeFn_smul c (ind μ hD 1)] with z hz ha hb
  rw [hz, hb, Pi.smul_apply, ha]
  by_cases h : z ∈ D <;> simp [h]

theorem ind_inter {D E : Set Ω} (hd : MeasurableSet D) (he : MeasurableSet E) :
    Product (ind μ (hd.inter he) 1) (ind μ hd 1) (ind μ he 1) := by
  filter_upwards [ind_ae (μ := μ) (hd.inter he) 1, ind_ae (μ := μ) hd 1,
    ind_ae (μ := μ) he 1] with z hz ha hb
  rw [hz, Pi.mul_apply, ha, hb]
  by_cases h : z ∈ D <;> by_cases k : z ∈ E <;> simp [h, k]

theorem pull_ind {E : Set X} (he : MeasurableSet E) :
    pull hx (ind ν he 1) = ind μ (he.preimage hx.measurable) 1 := by
  apply Lp.ext
  filter_upwards [pull_ae hx (ind ν he 1),
    hx.quasiMeasurePreserving.ae_eq_comp (ind_ae (μ := ν) he 1),
    ind_ae (μ := μ) (he.preimage hx.measurable) 1] with z hz ha hb
  rw [hz, ha, hb]
  by_cases h : x z ∈ E <;> simp [h]

theorem weight_ind {D E : Set Ω} (hd : MeasurableSet D) (he : MeasurableSet E)
    {b : H μ} {B : ℝ} (hb : Bdd B b) (h : b = ind μ hd 1) :
    weight hb (ind μ he 1) = ind μ (hd.inter he) 1 := by
  exact prod_unique (weight_prod _ _) (by rw [h]; exact ind_inter _ _)

theorem ind_pair {D E : Set Ω} (hd : MeasurableSet D) (he : MeasurableSet E) :
    ⟪ind μ hd 1, ind μ he 1⟫ = μ.real (D ∩ E) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hd he

omit [IsProbabilityMeasure ν] in
theorem separate_of_generator (hL : L ≤ mo) {C : Set (Set Ω)}
    (hgen : L = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C) (hu : univ ∈ C)
    {a b : H μ} (ht : ∀ E ∈ C, ∃ he : MeasurableSet E, ⟪a, ind μ he 1⟫ = ⟪b, ind μ he 1⟫) :
    Q hL a = Q hL b := by
  have hi := (Lp.memLp (a-b)).integrable one_le_two
  have h₀ (E) (hE : E ∈ C) : (∫ z in E, (a-b : H μ) z ∂μ) = 0 := by
    obtain ⟨he, h⟩ := ht E hE
    have hk : ⟪ind μ he 1, a-b⟫ = ∫ z in E, (a-b : H μ) z ∂μ :=
      L2.inner_indicatorConstLp_one he (measure_ne_top _ _) _
    rw [← hk, real_inner_comm, inner_sub_left, h, sub_self]
  have hall := Seeds.extend_zero hL hgen hpi hi (by simpa using h₀ _ hu) h₀
  have heq : (0 : Ω → ℝ) =ᵐ[μ] μ[⇑(a-b : H μ)|L] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hL hi (fun _ _ _ => integrableOn_zero)
    · intro E hE _
      rw [hall E hE]; simp
    · exact aestronglyMeasurable_zero
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Lp.ext ((Q_ae hL (a-b)).trans (heq.symm.trans (Lp.coeFn_zero ℝ 2 μ).symm))

omit [IsProbabilityMeasure ν] in
theorem subspace_weak (hK : K ≤ mo) {u : S → H μ} {v : H μ}
    {C : ℝ} (hc : 0 < C) (hu : ∀ s, ‖u s‖ ≤ C) (hv : ‖v‖ ≤ C)
    (h : ∀ D : Set Ω, ∀ hd : MeasurableSet[K] D,
      Tendsto (fun s => ⟪ind μ (hK _ hd) 1, u s⟫) q (𝓝 ⟪ind μ (hK _ hd) 1, v⟫))
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) :
    Tendsto (fun s => ⟪a, u s⟫) q (𝓝 ⟪a, v⟫) := by
  refine Lp.induction_stronglyMeasurable hK (by simp)
    (fun a : H μ => Tendsto (fun s => ⟪a, u s⟫) q (𝓝 ⟪a, v⟫))
    ?_ ?_ ?_ a ha
  · intro c D hD _
    rw [Lp.simpleFunc.coe_indicatorConst]
    change Tendsto (fun s => ⟪ind μ (hK _ hD) c, u s⟫) q (𝓝 ⟪ind μ (hK _ hD) c, v⟫)
    simp only [ind_scale _ c, real_inner_smul_left]
    exact tendsto_const_nhds.mul (h D hD)
  · intro f g hf hg _ _ _ ha hb
    simp only [inner_add_left]
    exact ha.add hb
  · exact (Szemeredi.Graph.closed_weak_test (L := (q : Filter S)) hc hu hv).preimage
      continuous_subtype_val

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem dual_weight {a b : H μ} {B : ℝ} (hb : Bdd B b) (e : H ν) :
    ⟪a, weight hb (pull hx e)⟫ = ⟪e, collapse hx (weight hb a)⟫ := by
  rw [real_inner_comm _ e, inner_collapse, inner_prod (weight_prod _ _) (weight_prod _ _)]

theorem limit_of_indicators (hK : K ≤ mo) (t : Test S μ) (hb : t.bound ≤ 1)
    (h : ∀ D : Set Ω, ∀ hd : MeasurableSet[K] D, ∀ E : Set X, ∀ he : MeasurableSet E,
      Tendsto (fun s => ⟪ind μ (hK _ hd) 1, weight (t.oldBound s)
        (pull hx (U (hR s) (ind ν he 1)))⟫) q
        (𝓝 ⟪ind μ (hK _ hd) 1, weight t.obsBound (pull hy (ind ν he 1))⟫))
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) (e : H ν) :
    Tendsto (fun s => ⟪a, weight (t.oldBound s) (pull hx (U (hR s) e))⟫) q
      (𝓝 ⟪a, weight t.obsBound (pull hy e)⟫) := by
  have bound {z : H μ} (hz : Bdd t.bound z) (v : H μ) :
      ‖weight hz v‖ ≤ ‖v‖ :=
    (weight_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
  have left (E : Set X) (he : MeasurableSet E) :
      Tendsto (fun s => ⟪a, weight (t.oldBound s) (pull hx (U (hR s) (ind ν he 1)))⟫) q
        (𝓝 ⟪a, weight t.obsBound (pull hy (ind ν he 1))⟫) := by
    refine subspace_weak hK (C := ‖ind ν he 1‖ + 1) (by positivity) ?_ ?_
      (fun D hd => h D hd E he) ha
    · intro s
      refine (bound _ _).trans ?_
      rw [(pull hx).norm_map, (U (hR s)).norm_map]
      exact le_add_of_nonneg_right zero_le_one
    · refine (bound _ _).trans ?_
      rw [(pull hy).norm_map]
      exact le_add_of_nonneg_right zero_le_one
  let f (s : S) := collapse (hR s) (collapse hx (weight (t.oldBound s) a))
  let g := collapse hy (weight t.obsBound a)
  have aux (v : H ν) (s : S) : ⟪a, weight (t.oldBound s) (pull hx (U (hR s) v))⟫ =
      ⟪v, f s⟫ := by
    rw [dual_weight, real_inner_comm _ v, real_inner_comm _ (U (hR s) v)]
    exact (inner_collapse (hR s) _ v).symm
  simp only [aux, dual_weight] at left ⊢
  refine Szemeredi.Graph.all_generator.weak (μ := (⟨ν, inferInstance⟩ : ProbabilityMeasure X))
    (f := f) (g := g) (c := ‖a‖ + 1) (by positivity) ?_ ?_ left e
  · intro s
    exact (collapse_norm _ _).trans ((collapse_norm _ _).trans
      ((bound _ _).trans (le_add_of_nonneg_right zero_le_one)))
  · exact (collapse_norm _ _).trans ((bound _ _).trans (le_add_of_nonneg_right zero_le_one))

end Szemeredi.Moments
