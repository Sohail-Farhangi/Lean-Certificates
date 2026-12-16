module
public import Katznelson.ReadData

/-! Union bound for the strong reading test at every lag. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X] {P : Lens X} {T : System X} {D : Archive} {L : ℕ → ℕ}

namespace Reader
variable (W : Reader P T D L)

def Uniform (μ : ProbabilityMeasure X) :=
  ∀ i z, (μ : Measure X) {x | W.w i x = z} ≤ (W.V i : ℝ≥0∞)⁻¹

def Follows (μ : ProbabilityMeasure X) (p : Profile) :=
  Tendsto (fun i => (μ : Measure X) {x | W.b i x ≠ p}) atTop (𝓝 0)

omit [BorelSpace X] [MetrizableSpace X] in
theorem budget {μ : ProbabilityMeasure X} (h : W.Uniform μ) (i : ℕ) (z : Finset ℤ)
    (hz : z.card ≤ 61*W.M i) :
    (μ : Measure X) {x | W.w i x ∈ z} ≤ 61 * ((W.M i : ℝ≥0∞) / W.V i) := by
  refine le_trans (b := ∑ _t ∈ z, (W.V i : ℝ≥0∞)⁻¹) ?_ ?_
  · refine (measure_mono ?_).trans ((measure_biUnion_finset_le z
      (fun t => {x | W.w i x = t})).trans (Finset.sum_le_sum (fun t _ => h i t)))
    intro x hx
    exact mem_iUnion₂.mpr ⟨W.w i x,hx,rfl⟩
  rw [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,← mul_assoc]
  exact mul_le_mul_left (show (z.card:ℝ≥0∞) ≤ 61 * W.M i by exact_mod_cast hz) _

omit [BorelSpace X] [MetrizableSpace X] in
theorem lost {μ : ProbabilityMeasure X} (h : W.Uniform μ) (i : ℕ) :
    (μ : Measure X) {x | W.w i x ∈ Carry.zone (W.V i) (W.lo i) (W.hi i) (W.M i)} ≤
      61 * ((W.M i : ℝ≥0∞) / W.V i) := by
  exact W.budget h i _ (Carry.zone_size (W.V i) (W.lo i) (W.hi i) (W.M i))

variable [CompactSpace X]

theorem bound {μ : ProbabilityMeasure X} (h : W.Uniform μ) (i : ℕ) (p : Profile) :
    (graphLaw T μ (L i) : Measure (X × X)) (P.test (p (D.question i)))ᶜ ≤
      61 * ((W.M i : ℝ≥0∞) / W.V i) + (μ : Measure X) {x | W.b i x ≠ p} := by
  have hmap : Continuous (fun x => (x,T (L i) x)) := continuous_id.prodMk (T.cont _)
  have hm : MeasurableSet (P.test (p (D.question i)))ᶜ := (P.closed _).measurableSet.compl
  rw [graphLaw, μ.map_apply' hmap.measurable.aemeasurable hm]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add (W.lost h i) le_rfl))
  intro x hx
  by_contra hv
  simp only [mem_union,mem_ofPred_eq,not_or] at hv
  obtain ⟨hz,he⟩ := hv
  have hp : W.b i x = p := not_not.mp he
  obtain ⟨ha,hb⟩ := Carry.clear_zone (lo:=W.lo i) (hi:=W.hi i) (M:=W.M i) (W.lt i x) hz
  exact hx (by rw [← hp]; exact W.read i x ha hb)


theorem failure_zero {μ : ProbabilityMeasure X} (h : W.Uniform μ) {p : Profile}
    (hp : W.Follows μ p) :
    Tendsto (fun i => (graphLaw T μ (L i) : Measure (X × X)) (P.test (p (D.question i)))ᶜ)
      atTop (𝓝 0) := by
  have hm : Tendsto (fun i => 61 * ((W.M i : ℝ≥0∞) / W.V i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a:=61) W.rare (Or.inr (by finiteness))
  have hu := hm.add hp
  rw [zero_add] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => zero_le) (fun i => W.bound h i p)

/-- Lemma 19.1: the mass tends to 1, with the answer changing with i. -/
theorem read_limit {μ : ProbabilityMeasure X} (h : W.Uniform μ) {p : Profile}
    (hp : W.Follows μ p) :
    Tendsto (fun i => (graphLaw T μ (L i) : Measure (X × X)) (P.test (p (D.question i))))
      atTop (𝓝 1) := by
  have e := (ENNReal.tendsto_sub (a:=1) (b:=0) (Or.inl ENNReal.one_ne_top)).comp
    (tendsto_const_nhds.prodMk_nhds (W.failure_zero h hp))
  rw [tsub_zero] at e
  apply e.congr'
  filter_upwards with i
  simp only [Function.comp_apply]
  have hm : MeasurableSet (P.test (p (D.question i)))ᶜ := (P.closed _).measurableSet.compl
  rw [← prob_compl_eq_one_sub hm,compl_compl]


theorem identify {μ : ProbabilityMeasure X} (h : W.Uniform μ) {p q : Profile}
    (hp : W.Follows μ p) (hq : Carries D T L q μ)
    (hr : D.Repeats) (rule : P.Rule D T) : q = p := by
  funext k
  obtain ⟨φ,hφ,hk,ν,hw⟩ := graph_cluster hr T μ L k
  have hu : Tendsto (fun n => (graphLaw T μ (L (φ n)) : Measure (X × X))
      (P.test (p k))ᶜ) atTop (𝓝 0) := by
    apply ((W.failure_zero h hp).comp hφ).congr'
    filter_upwards [hk] with n hn
    simp only [Function.comp_apply,hn]
  have hz : (ν : Measure (X × X)) (P.test (p k))ᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw
      (P.closed (p k)).isOpen_compl).trans hu.liminf_eq.le)
  have hb : ∀ᵐ z ∂(ν : Measure (X × X)), z ∈ P.test (p k) := hz
  obtain ⟨z,hz,hz'⟩ := ((hq k φ hφ hk ν hw).and hb).exists
  exact unit_inj (((P.in_safe rule k (q k) hz) hz'.1).symm.trans hz'.2)

end Reader

end Katznelson.Reading
end
