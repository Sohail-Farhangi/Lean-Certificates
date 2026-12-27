module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Order.Zorn
public import Mathlib.Order.Minimal

@[expose] public section
noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal

namespace Szemeredi
/-!
## Existence of an extreme maximizer

We work with a family of continuous real coordinates separating points.
This avoids imposing any vector-space structure on probability measures.
A face is a nonempty closed subset of the original compact set which
contains both ends of every proper convex decomposition of one of its points.
-/

private theorem endpoints_at_max {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (heq : x = a * y + b * z) (hy : y ≤ x) (hz : z ≤ x) :
    y = x ∧ z = x := by
  have hm : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
  constructor
  · refine hy.antisymm (le_of_not_gt fun h ↦ ?_)
    have hh := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
      (mul_le_mul_of_nonneg_left hz hb.le)
    exact hh.ne (heq.symm.trans hm.symm)
  · refine hz.antisymm (le_of_not_gt fun h ↦ ?_)
    have hh := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hy ha.le)
      (mul_lt_mul_of_pos_left h hb)
    exact hh.ne (heq.symm.trans hm.symm)

private theorem extreme_maximizer {Y I : Type*} [TopologicalSpace Y] [T2Space Y]
    (K : Set Y) (hK : IsCompact K) (hne : K.Nonempty)
    (f : I → Y → ℝ) (hc : ∀ i, Continuous (f i))
    (hsep : ∀ x y, (∀ i, f i x = f i y) → x = y) (i₀ : I) :
    ∃ x ∈ K, (∀ y ∈ K, f i₀ y ≤ f i₀ x) ∧
      ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        (∀ i, f i x = a * f i y + b * f i z) → y = x := by
  let faces : Set (Set Y) := {A | A.Nonempty ∧ IsClosed A ∧ A ⊆ K ∧
    ∀ x ∈ A, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      (∀ i, f i x = a * f i y + b * f i z) → y ∈ A ∧ z ∈ A}
  have cut : ∀ A ∈ faces, ∀ i : I,
      ∃ B ∈ faces, B ⊆ A ∧ ∀ x ∈ B, ∀ y ∈ A, f i y ≤ f i x := by
    intro A hA i
    obtain ⟨u, hu, hmax⟩ :=
      (hK.of_isClosed_subset hA.2.1 hA.2.2.1).exists_isMaxOn hA.1 (hc i).continuousOn
    have hle := isMaxOn_iff.mp hmax
    refine ⟨A ∩ {x | f i x = f i u}, ⟨⟨u, hu, rfl⟩, hA.2.1.inter
      (isClosed_eq (hc i) continuous_const), inter_subset_left.trans hA.2.2.1, ?_⟩,
      inter_subset_left, ?_⟩
    · intro x hx y hy z hz a b ha hb hab heq
      obtain ⟨hy', hz'⟩ := hA.2.2.2 x hx.1 y hy z hz a b ha hb hab heq
      have hx' : f i x = f i u := hx.2
      obtain ⟨hyx, hzx⟩ := endpoints_at_max ha hb hab (heq i)
        ((hle y hy').trans hx'.ge) ((hle z hz').trans hx'.ge)
      exact ⟨⟨hy', hyx.trans hx'⟩, ⟨hz', hzx.trans hx'⟩⟩
    · intro x hx y hy
      exact (hle y hy).trans (show f i x = f i u from hx.2).ge
  have hbase : K ∈ faces := by
    refine ⟨hne, hK.isClosed, Subset.rfl, ?_⟩
    intro x _ y hy z hz _ _ _ _ _ _
    exact ⟨hy, hz⟩
  obtain ⟨K₀, hK₀, _, hopt⟩ := cut K hbase i₀
  have hchain : ∀ c ⊆ faces, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ B ∈ faces, ∀ A ∈ c, B ⊆ A := by
    intro c hc' hd hn
    refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun A hA ↦ (hc' hA).2.1, ?_, ?_⟩,
      fun A hA ↦ sInter_subset_of_mem hA⟩
    · have : Nonempty c := hn.to_subtype
      rw [sInter_eq_iInter]
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
        (fun A B ↦ ?_) (fun A ↦ (hc' A.property).1)
        (fun A ↦ hK.of_isClosed_subset (hc' A.property).2.1 (hc' A.property).2.2.1)
        (fun A ↦ (hc' A.property).2.1)
      obtain h | h := hd.total A.property B.property
      exacts [⟨A, Subset.rfl, h⟩, ⟨B, h, Subset.rfl⟩]
    · obtain ⟨A, hA⟩ := hn
      exact (sInter_subset_of_mem hA).trans (hc' hA).2.2.1
    · intro x hx y hy z hz a b ha hb hab heq
      have h : ∀ A ∈ c, y ∈ A ∧ z ∈ A := fun A hA ↦
        (hc' hA).2.2.2 x (mem_sInter.mp hx A hA) y hy z hz a b ha hb hab heq
      exact ⟨mem_sInter.mpr (fun A hA ↦ (h A hA).1),
        mem_sInter.mpr (fun A hA ↦ (h A hA).2)⟩
  obtain ⟨F, hF₀, hmin⟩ := zorn_superset_nonempty faces hchain K₀ hK₀
  have hF : F ∈ faces := hmin.prop
  obtain ⟨x, hx⟩ := hF.1
  refine ⟨x, hF.2.2.1 hx, hopt x (hF₀ hx), ?_⟩
  intro y hy z hz a b ha hb hab heq
  have hy' := (hF.2.2.2 x hx y hy z hz a b ha hb hab heq).1
  apply hsep
  intro i
  obtain ⟨B, hB, hBF, hbest⟩ := cut F hF i
  have hFB : F ⊆ B := hmin.2 hB hBF
  exact (hbest x (hFB hx) y hy').antisymm (hbest y (hFB hy') x hx)

/-- Invariant laws form a closed subset of the weak topology. There is no need for
invertibility of the maps or even a multiplication on their index set. -/
theorem invariant_laws_closed {S X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (T : S → X → X) (hT : ∀ s, Continuous (T s)) :
    IsClosed {μ : ProbabilityMeasure X | ∀ s, MeasurePreserving (T s) (μ : Measure X) μ} := by
  have heq : {μ : ProbabilityMeasure X | ∀ s, MeasurePreserving (T s) (μ : Measure X) μ} =
      ⋂ s, {μ : ProbabilityMeasure X | μ.map (T s) = μ} := by
    ext μ
    rw [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h s
      exact ProbabilityMeasure.toMeasure_injective (h s).map_eq
    · intro h s
      exact ⟨(hT s).measurable, congrArg ProbabilityMeasure.toMeasure
        (show μ.map (T s) = μ from h s)⟩
  rw [heq]
  exact isClosed_iInter fun s ↦ isClosed_eq (ProbabilityMeasure.continuous_map (hT s)) continuous_id

private def restrictedLaw {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    (A : Set X) (h : (μ : Measure X) A ≠ 0) : ProbabilityMeasure X :=
  ⟨ProbabilityTheory.cond (μ : Measure X) A, ProbabilityTheory.cond_isProbabilityMeasure h⟩

private theorem restrictedLaw_preserving {X : Type*} [MeasurableSpace X]
    {μ : ProbabilityMeasure X} {A : Set X} (h : (μ : Measure X) A ≠ 0) (hA : MeasurableSet A)
    {t : X → X} (ht : MeasurePreserving t (μ : Measure X) μ)
    (hinv : t ⁻¹' A =ᵐ[(μ : Measure X)] A) :
    MeasurePreserving t (restrictedLaw μ A h : Measure X) (restrictedLaw μ A h) := by
  have hp := ht.restrict_preimage hA
  rw [Measure.restrict_congr_set hinv] at hp
  exact hp.smul_measure (((μ : Measure X) A)⁻¹)

private theorem restrictedLaw_integral {X : Type*} [MeasurableSpace X]
    {μ : ProbabilityMeasure X} {A : Set X} (h : (μ : Measure X) A ≠ 0) (g : X → ℝ) :
    (μ : Measure X).real A * (∫ x, g x ∂(restrictedLaw μ A h : Measure X)) =
      ∫ x in A, g x ∂(μ : Measure X) := by
  rw [measureReal_def, ← smul_eq_mul, ← integral_smul_measure]
  have heq : (μ : Measure X) A • (restrictedLaw μ A h : Measure X) =
      (μ : Measure X).restrict A := by
    change (μ : Measure X) A • (((μ : Measure X) A)⁻¹ • (μ : Measure X).restrict A) = _
    rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]
  rw [heq]

/-- Existence and ergodicity of a maximizing probability for a clopen event.
Ergodicity is stated for invariant sets modulo null sets. -/
theorem exists_ergodic_maximizer {S X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] (T : S → X → X)
    (hT : ∀ s, Continuous (T s)) (E : Set X) (hE : IsClopen E)
    (hne : ∃ μ : ProbabilityMeasure X, ∀ s, MeasurePreserving (T s) (μ : Measure X) μ) :
    ∃ μ : ProbabilityMeasure X, (∀ s, MeasurePreserving (T s) (μ : Measure X) μ) ∧
      (∀ ν : ProbabilityMeasure X, (∀ s, MeasurePreserving (T s) (ν : Measure X) ν) →
        (ν : Measure X).real E ≤ (μ : Measure X).real E) ∧
      (∀ A : Set X, MeasurableSet A → (∀ s, (T s) ⁻¹' A =ᵐ[(μ : Measure X)] A) →
        (μ : Measure X) A = 0 ∨ (μ : Measure X) Aᶜ = 0) := by
  let K := {μ : ProbabilityMeasure X | ∀ s, MeasurePreserving (T s) (μ : Measure X) μ}
  let f := fun (g : X →ᵇ ℝ) (μ : ProbabilityMeasure X) ↦ ∫ x, g x ∂(μ : Measure X)
  have hc : ∀ g, Continuous (f g) :=
    fun g ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  have hsep : ∀ μ ν, (∀ g, f g μ = f g ν) → μ = ν :=
    fun _ _ he ↦ ProbabilityMeasure.toMeasure_injective
      (ext_of_forall_integral_eq_of_IsFiniteMeasure he)
  let i₀ := BoundedContinuousFunction.indicator E hE
  obtain ⟨μ, hμ, hmax, hext⟩ :=
    extreme_maximizer K (invariant_laws_closed T hT).isCompact hne f hc hsep i₀
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro ν hν
    have hm : ∀ ρ, f i₀ ρ = (ρ : Measure X).real E :=
      fun ρ ↦ integral_indicator_one hE.isClosed.measurableSet
    rw [← hm ν, ← hm μ]
    exact hmax ν hν
  intro A hA hi
  by_cases h₁ : (μ : Measure X) A = 0
  · exact Or.inl h₁
  by_cases h₂ : (μ : Measure X) Aᶜ = 0
  · exact Or.inr h₂
  have hr : restrictedLaw μ A h₁ ∈ K :=
    fun s ↦ restrictedLaw_preserving h₁ hA (hμ s) (hi s)
  have hr' : restrictedLaw μ Aᶜ h₂ ∈ K :=
    fun s ↦ restrictedLaw_preserving h₂ hA.compl (hμ s) (Filter.EventuallyEqSet.compl (hi s))
  have hsum : (μ : Measure X).real A + (μ : Measure X).real Aᶜ = 1 :=
    (measureReal_add_measureReal_compl hA).trans probReal_univ
  have he : restrictedLaw μ A h₁ = μ := by
    refine hext _ hr _ hr' _ _ (ENNReal.toReal_pos h₁ (measure_ne_top _ _))
      (ENNReal.toReal_pos h₂ (measure_ne_top _ _)) hsum ?_
    intro g
    dsimp only [f]
    rw [← measureReal_def, ← measureReal_def, restrictedLaw_integral h₁, restrictedLaw_integral h₂]
    exact (integral_add_compl hA (g.integrable _)).symm
  have hfull : (μ : Measure X) A = 1 := by
    calc
      _ = (restrictedLaw μ A h₁ : Measure X) A :=
        congrArg (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) A) he.symm
      _ = 1 := ProbabilityTheory.cond_apply_self h₁ (measure_ne_top _ _)
  exact Or.inr (by rw [measure_compl hA (measure_ne_top _ _), measure_univ, hfull, tsub_self])

end Szemeredi
