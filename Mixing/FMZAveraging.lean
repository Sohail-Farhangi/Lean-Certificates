module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.Finset.Image
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Ultrafilter
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-! ## Mixing.SupportingJdLG.MeasuredMeans -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# Means on essentially bounded measurable functions

The positive functional and the return-time arguments in Theorem 4.2 of
arXiv:2509.24003v3 use Mathlib's real `Lp` at exponent `∞`. This works for
infinite base measure and requires no countable additivity of the mean.
-/

section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Mixing.JdLGBridge

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- Constant functions are essentially bounded on an arbitrary measure space. -/
theorem memLp_top_constant (c : ℝ) : MemLp (fun _ : S ↦ c) ∞ μ :=
  memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (ae_of_all _ fun _ ↦ le_rfl)

/-- A positive normalized linear functional on real `L∞(μ)`. Positivity is
expressed using the almost everywhere order on representatives. -/
structure MeasuredMean (μ : Measure S) where
  functional : Lp ℝ ∞ μ →ₗ[ℝ] ℝ
  monotone' : ∀ a b, (∀ᵐ x ∂μ, a x ≤ b x) → functional a ≤ functional b
  unit' : functional ((memLp_top_constant (μ := μ) 1).toLp (fun _ ↦ 1)) = 1

namespace MeasuredMean

variable (m : MeasuredMean μ)

/-- Evaluate the mean on an essentially bounded measurable representative. -/
noncomputable def value (f : S → ℝ) (hf : MemLp f ∞ μ) : ℝ := m.functional (hf.toLp f)

theorem value_congr_ae {f g : S → ℝ} {hf : MemLp f ∞ μ} {hg : MemLp g ∞ μ}
    (h : f =ᵐ[μ] g) : m.value f hf = m.value g hg := by
  apply congrArg m.functional
  exact Lp.ext ((MemLp.coeFn_toLp hf).trans (h.trans (MemLp.coeFn_toLp hg).symm))

theorem value_mono {f g : S → ℝ} {hf : MemLp f ∞ μ} {hg : MemLp g ∞ μ}
    (h : ∀ᵐ x ∂μ, f x ≤ g x) : m.value f hf ≤ m.value g hg := by
  apply m.monotone'
  filter_upwards [h, MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with x hx hfx hgx
  rwa [hfx, hgx]

theorem value_add {f g : S → ℝ} (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) :
    m.value (f + g) (hf.add hg) = m.value f hf + m.value g hg := by
  exact (congrArg m.functional (MemLp.toLp_add hf hg)).trans (map_add m.functional _ _)

theorem value_smul (c : ℝ) {f : S → ℝ} (hf : MemLp f ∞ μ) :
    m.value (c • f) (hf.const_smul c) = c * m.value f hf := by
  exact (congrArg m.functional (MemLp.toLp_const_smul c hf)).trans (map_smul m.functional c _)

theorem value_one : m.value (fun _ ↦ 1) (memLp_top_constant 1) = 1 := m.unit'

theorem value_constant (c : ℝ) : m.value (fun _ ↦ c) (memLp_top_constant c) = c := by
  calc
    _ = m.value (c • (fun _ ↦ 1)) ((memLp_top_constant 1).const_smul c) :=
      m.value_congr_ae (ae_of_all _ fun _ ↦ (mul_one c).symm)
    _ = c * m.value (fun _ ↦ 1) (memLp_top_constant 1) := m.value_smul c _
    _ = c := by rw [m.value_one, mul_one]

theorem value_nonneg {f : S → ℝ} (hf : MemLp f ∞ μ) (h : ∀ᵐ x ∂μ, 0 ≤ f x) :
    0 ≤ m.value f hf := by
  rw [← m.value_constant 0]
  exact m.value_mono h

theorem memLp_indicator_one {A : Set S} (hA : MeasurableSet A) :
    MemLp (A.indicator (fun _ ↦ (1 : ℝ))) ∞ μ := by
  have hm : Measurable (A.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hA
  apply memLp_top_of_bound hm.aestronglyMeasurable 1
  exact ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ A <;> simp [hx]

/-- The mass of a measurable set is the value of its indicator. -/
noncomputable def mass (A : Set S) (hA : MeasurableSet A) : ℝ :=
  m.value (A.indicator (fun _ ↦ 1)) (memLp_indicator_one hA)

theorem mass_nonneg {A : Set S} (hA : MeasurableSet A) : 0 ≤ m.mass A hA := by
  refine m.value_nonneg _ (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ A <;> simp [hx]

theorem mass_mono {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : A ⊆ B) :
    m.mass A hA ≤ m.mass B hB := by
  apply m.value_mono
  refine ae_of_all _ fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp [hx, h hx]
  · by_cases hy : x ∈ B <;> simp [hx, hy]

theorem mass_univ : m.mass Set.univ MeasurableSet.univ = 1 := by
  rw [← m.value_one]
  apply m.value_congr_ae
  exact ae_of_all _ fun x ↦ Set.indicator_of_mem (Set.mem_univ x) _

theorem mass_le_one {A : Set S} (hA : MeasurableSet A) : m.mass A hA ≤ 1 :=
  (m.mass_mono hA MeasurableSet.univ (subset_univ A)).trans_eq m.mass_univ

theorem mass_compl_add {A : Set S} (hA : MeasurableSet A) :
    m.mass A hA + m.mass Aᶜ hA.compl = 1 := by
  calc
    _ = m.value _ ((memLp_indicator_one hA).add (memLp_indicator_one hA.compl)) :=
      (m.value_add _ _).symm
    _ = m.value (fun _ ↦ 1) (memLp_top_constant 1) := by
      apply m.value_congr_ae
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ A <;> simp [Pi.add_apply, hx]
    _ = 1 := m.value_one

theorem mass_union_le {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    m.mass (A ∪ B) (hA.union hB) ≤ m.mass A hA + m.mass B hB := by
  refine le_trans ?_ (m.value_add (memLp_indicator_one hA) (memLp_indicator_one hB)).le
  apply m.value_mono
  refine ae_of_all _ fun x ↦ ?_
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    simp [Pi.add_apply, ha, hb]

theorem mass_inter_eq_one {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : m.mass A hA = 1) (hb : m.mass B hB = 1) : m.mass (A ∩ B) (hA.inter hB) = 1 := by
  have ha' : m.mass Aᶜ hA.compl = 0 := by linarith [m.mass_compl_add hA]
  have hb' : m.mass Bᶜ hB.compl = 0 := by linarith [m.mass_compl_add hB]
  have hz : m.mass (Aᶜ ∪ Bᶜ) (hA.compl.union hB.compl) = 0 := by
    apply le_antisymm _ (m.mass_nonneg (hA.compl.union hB.compl))
    simpa only [ha', hb', zero_add] using m.mass_union_le hA.compl hB.compl
  have hz' : m.mass (A ∩ B)ᶜ (hA.inter hB).compl = 0 := by
    simpa only [compl_inter] using hz
  linarith [m.mass_compl_add (hA.inter hB)]

/-- Supersets of measurable sets of full mean form a filter. -/
noncomputable def fullMassFilter : Filter S where
  sets := {A | ∃ B : Set S, ∃ hB : MeasurableSet B, m.mass B hB = 1 ∧ B ⊆ A}
  univ_sets := ⟨Set.univ, MeasurableSet.univ, m.mass_univ, Subset.rfl⟩
  sets_of_superset := fun ⟨B, hB, hm, hsub⟩ h ↦ ⟨B, hB, hm, hsub.trans h⟩
  inter_sets := fun ⟨A, hA, ha, hsubA⟩ ⟨B, hB, hb, hsubB⟩ ↦
    ⟨A ∩ B, hA.inter hB, m.mass_inter_eq_one hA hB ha hb, inter_subset_inter hsubA hsubB⟩

theorem mem_fullMassFilter_iff {A : Set S} (hA : MeasurableSet A) :
    A ∈ m.fullMassFilter ↔ m.mass A hA = 1 := by
  constructor
  · rintro ⟨B, hB, hb, hsub⟩
    exact le_antisymm (m.mass_le_one hA) (hb ▸ m.mass_mono hB hA hsub)
  · exact fun h ↦ ⟨A, hA, h, Subset.rfl⟩

/-- A left-invariant mean has the same value on a function and each of its
left translates. The measured-semigroup hypotheses ensure the translates
admit the indicated `L∞` representatives. -/
def IsLeftInvariant [Mul S] : Prop :=
  ∀ (s : S) (f : S → ℝ) (hf : MemLp f ∞ μ) (ht : MemLp (f ∘ (s * ·)) ∞ μ),
    m.value (f ∘ (s * ·)) ht = m.value f hf

/-- The Markov-inequality and boundedness arguments from Theorem 4.2(ii) and
(iii), applied to one nonnegative test function. -/
theorem value_eq_zero_iff_mass_tail_eq_zero {f : S → ℝ} (hfm : Measurable f)
    (hf : MemLp f ∞ μ) (hnonneg : ∀ x, 0 ≤ f x) (C : ℝ) (hbound : ∀ x, f x ≤ C) :
    m.value f hf = 0 ↔ ∀ ε : ℝ, 0 < ε →
      m.mass {x | ε ≤ f x} (measurableSet_le measurable_const hfm) = 0 := by
  constructor
  · intro h ε hε
    let A : Set S := {x | ε ≤ f x}
    have hA : MeasurableSet A := measurableSet_le measurable_const hfm
    have hmono : ε * m.mass A hA ≤ m.value f hf := by
      rw [mass, ← m.value_smul]
      apply m.value_mono
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ A
      · have hfx : ε ≤ f x := hx
        simpa only [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hx, mul_one] using hfx
      · simpa only [Pi.smul_apply, smul_eq_mul, Set.indicator_of_notMem hx, mul_zero]
          using hnonneg x
    rw [h] at hmono
    exact le_antisymm (nonpos_of_mul_nonpos_right hmono hε) (m.mass_nonneg hA)
  · intro h
    apply le_antisymm _ (m.value_nonneg hf (ae_of_all _ hnonneg))
    apply le_of_forall_pos_le_add
    intro ε hε
    let A : Set S := {x | ε ≤ f x}
    have hA : MeasurableSet A := measurableSet_le measurable_const hfm
    have hmono : m.value f hf ≤ ε + C * m.mass A hA := by
      rw [mass, ← m.value_smul, ← m.value_constant ε, ← m.value_add]
      apply m.value_mono
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ A
      · simp only [Pi.add_apply, Pi.smul_apply, Set.indicator_of_mem hx, smul_eq_mul, mul_one]
        linarith [hbound x]
      · have hlt : f x < ε := lt_of_not_ge hx
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply, hx] using hlt.le
    have hzero : m.mass A hA = 0 := h ε hε
    simpa [hzero] using hmono

end MeasuredMean
end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.MeasuredReturns -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# Coefficient moments and weak returns for a measured mean

The argument for Theorem 4.2(ii) and (iii) uses the topology induced by all
dual evaluations. A positive normalized mean gives a full-mass filter, so
the topology supplies all finite intersections of coefficient tests.
-/

section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Mixing.JdLGBridge.MeasuredMean

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
  (m : MeasuredMean μ)

/-- When all open preimages are measurable, convergence in the full-mass
filter is the assertion that each neighborhood has return mass one. -/
theorem tendsto_fullMassFilter_iff {X : Type*} [TopologicalSpace X]
    (φ : S → X) (y : X) (hφ : ∀ U : Set X, IsOpen U → MeasurableSet (φ ⁻¹' U)) :
    Tendsto φ m.fullMassFilter (𝓝 y) ↔
      ∀ U : Set X, ∀ hU : IsOpen U, y ∈ U → m.mass (φ ⁻¹' U) (hφ U hU) = 1 := by
  constructor
  · intro h U hU hy
    exact (m.mem_fullMassFilter_iff (hφ U hU)).1 ((tendsto_def.1 h) U (hU.mem_nhds hy))
  · intro h
    apply tendsto_def.2
    intro V hV
    obtain ⟨U, hUV, hU, hy⟩ := mem_nhds_iff.1 hV
    have hmem := (m.mem_fullMassFilter_iff (hφ U hU)).2 (h U hU hy)
    exact m.fullMassFilter.sets_of_superset hmem (preimage_mono hUV)

private theorem mass_strictThreshold_eq_one_iff {f : S → ℝ} (hf : Measurable f) (ε : ℝ) :
    m.mass {s | f s < ε} (measurableSet_lt hf measurable_const) = 1 ↔
      m.mass {s | ε ≤ f s} (measurableSet_le measurable_const hf) = 0 := by
  have heq : {s | f s < ε}ᶜ = {s | ε ≤ f s} := by
    ext s
    simp
  have h := m.mass_compl_add (measurableSet_lt hf (measurable_const (a := ε)))
  have h' : m.mass {s | f s < ε} (measurableSet_lt hf measurable_const) +
      m.mass {s | ε ≤ f s} (measurableSet_le measurable_const hf) = 1 := by
    simpa only [heq] using h
  constructor <;> intro h₀ <;> linarith

/-- The positive-power moment of the absolute value of a bounded measurable
function is an actual `L∞` element. -/
theorem memLp_norm_rpow {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {g : S → F} (hg : Measurable g) {p : ℝ} (hp : 0 < p)
    {C : ℝ} (hC : ∀ s, ‖g s‖ ≤ C) : MemLp (fun s ↦ ‖g s‖ ^ p) ∞ μ := by
  have hm := (Real.continuous_rpow_const hp.le).measurable.comp hg.norm
  refine memLp_top_of_bound hm.aestronglyMeasurable (C ^ p) (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (hC s) hp.le

/-- Vanishing of one positive-power moment is equivalent to convergence to
zero in the mean filter for the underlying bounded scalar coefficient. -/
theorem norm_rpow_value_eq_zero_iff {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F]
    {g : S → F} (hg : Measurable g) {p : ℝ} (hp : 0 < p) {C : ℝ} (hC : ∀ s, ‖g s‖ ≤ C) :
    m.value (fun s ↦ ‖g s‖ ^ p) (memLp_norm_rpow hg hp hC) = 0 ↔
      Tendsto g m.fullMassFilter (𝓝 0) := by
  let f : S → ℝ := fun s ↦ ‖g s‖ ^ p
  have hfm : Measurable f := (Real.continuous_rpow_const hp.le).measurable.comp hg.norm
  have hnonneg (s : S) : 0 ≤ f s := Real.rpow_nonneg (norm_nonneg _) p
  have hfC (s : S) : f s ≤ C ^ p := Real.rpow_le_rpow (norm_nonneg _) (hC s) hp.le
  rw [m.value_eq_zero_iff_mass_tail_eq_zero hfm (memLp_norm_rpow hg hp hC) hnonneg _ hfC]
  constructor
  · intro h
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hpε : 0 < ε ^ p := Real.rpow_pos_of_pos hε _
    have hmeas := measurableSet_lt hfm (measurable_const (a := ε ^ p))
    have hset := (m.mem_fullMassFilter_iff hmeas).2
      ((m.mass_strictThreshold_eq_one_iff hfm (ε ^ p)).2 (h _ hpε))
    exact m.fullMassFilter.sets_of_superset hset fun s hs ↦ by
      change dist (g s) 0 < ε
      rw [dist_zero_right]
      exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp).1 hs
  · intro h ε hε
    have hmeas := measurableSet_lt hfm (measurable_const (a := ε))
    apply (m.mass_strictThreshold_eq_one_iff hfm ε).1
    apply (m.mem_fullMassFilter_iff hmeas).1
    have hroot : 0 < ε ^ p⁻¹ := Real.rpow_pos_of_pos hε _
    have ht := Metric.tendsto_nhds.1 h (ε ^ p⁻¹) hroot
    exact m.fullMassFilter.sets_of_superset ht fun s hs ↦ by
      change dist (g s) 0 < ε ^ p⁻¹ at hs
      rw [dist_zero_right] at hs
      change ‖g s‖ ^ p < ε
      have hlt := (Real.rpow_lt_rpow_iff (norm_nonneg _) hroot.le hp).2 hs
      rwa [← Real.rpow_mul hε.le, inv_mul_cancel₀ hp.ne', Real.rpow_one] at hlt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The equivalence of Theorem 4.2(ii) and (iii). The hypotheses are the
measurability and boundedness of the indicated tests. The left-invariance of
the mean is needed for its comparison with almost weak stability. -/
theorem weakReturns_iff_coefficientMoments (φ : S → E)
    (hopen : ∀ U : Set (WeakSpace ℂ E), IsOpen U →
      MeasurableSet ((fun s ↦ toWeakSpace ℂ E (φ s)) ⁻¹' U))
    (hmeas : ∀ f : StrongDual ℂ E, Measurable fun s ↦ f (φ s))
    (C : StrongDual ℂ E → ℝ) (hC : ∀ f : StrongDual ℂ E, ∀ s, ‖f (φ s)‖ ≤ C f)
    (p : ℝ) (hp : 0 < p) :
    (∀ U : Set (WeakSpace ℂ E), ∀ hU : IsOpen U, 0 ∈ U →
      m.mass ((fun s ↦ toWeakSpace ℂ E (φ s)) ⁻¹' U) (hopen U hU) = 1) ↔
      ∀ f : StrongDual ℂ E,
        m.value (fun s ↦ ‖f (φ s)‖ ^ p) (memLp_norm_rpow (hmeas f) hp (hC f)) = 0 := by
  rw [← m.tendsto_fullMassFilter_iff _ _ hopen]
  have hi : Function.Injective (topDualPairing ℂ E).flip :=
    separatingDual_iff_injective.mp (inferInstance : SeparatingDual ℂ E)
  have hweak := WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℂ E).flip hi
    (f := fun s ↦ φ s) (x := 0) (l := m.fullMassFilter)
  refine hweak.trans ?_
  change (∀ f : StrongDual ℂ E, Tendsto (fun s ↦ f (φ s)) m.fullMassFilter (𝓝 (f 0))) ↔ _
  simp only [map_zero]
  exact forall_congr' fun f ↦ (m.norm_rpow_value_eq_zero_iff (hmeas f) hp (hC f)).symm

end Mixing.JdLGBridge.MeasuredMean
end

/-! ## Mixing.SupportingJdLG.SeparateAveraging -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/








/-!
# Averaging a separately continuous function on compact spaces

The sequential selection lemma gives a pointwise approximating sequence from
any prescribed subset. It permits ordinary dominated convergence in the
passage from invariance on a dense representing semigroup to invariance on
its weak operator closure.
-/

section

open Filter MeasureTheory Set
open scoped Topology

namespace Mixing.JdLGBridge

section Selection

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y]

omit [TopologicalSpace X] [CompactSpace X] in
private theorem finite_samples (F : X → Y → ℝ) (hF : ∀ x, Continuous (F x))
    (A : Finset X) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset Y, ∀ y, ∃ z ∈ C, ∀ a ∈ A, dist (F a y) (F a z) < ε := by
  let U (z : Y) : Set Y := ⋂ a ∈ A, F a ⁻¹' Metric.ball (F a z) ε
  have hU (z : Y) : IsOpen (U z) :=
    isOpen_biInter_finset fun a _ ↦ Metric.isOpen_ball.preimage (hF a)
  have hcover : (Set.univ : Set Y) ⊆ ⋃ z, U z := by
    intro y _
    exact mem_iUnion.2 ⟨y, mem_iInter.2 fun _ ↦
      mem_iInter.2 fun _ ↦ Metric.mem_ball_self hε⟩
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  refine ⟨C, fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_iUnion.1 (hC (mem_univ y))
  obtain ⟨hzC, hy⟩ := mem_iUnion.1 hz
  exact ⟨z, hzC, fun a ha ↦ mem_iInter.1 (mem_iInter.1 hy a) ha⟩

omit [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y] in
private theorem approx_from_closure (F : X → Y → ℝ)
    (hF : ∀ y, Continuous fun x ↦ F x y) {D : Set X} {x : X} (hx : x ∈ closure D)
    (C : Finset Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ D, ∀ z ∈ C, dist (F a z) (F x z) < ε := by
  let U : Set X := ⋂ z ∈ C, (fun a ↦ F a z) ⁻¹' Metric.ball (F x z) ε
  have hU : IsOpen U := isOpen_biInter_finset fun z _ ↦ Metric.isOpen_ball.preimage (hF z)
  have hxU : x ∈ U := mem_iInter.2 fun _ ↦ mem_iInter.2 fun _ ↦ Metric.mem_ball_self hε
  obtain ⟨a, haU, haD⟩ := (mem_closure_iff.1 hx) U hU hxU
  exact ⟨a, haD, fun z hz ↦ mem_iInter.1 (mem_iInter.1 haU z) hz⟩

private theorem cluster_eq_of_dist_lt {Z : Type*} [TopologicalSpace Z] {u : ℕ → Z}
    {z : Z} (hz : MapClusterPt z atTop u) {g : Z → ℝ} (hg : Continuous g)
    {b : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hsmall : ∀ᶠ n in atTop, dist (g (u n)) b < ε n) : g z = b := by
  by_contra hn
  have hp : 0 < dist (g z) b / 2 := half_pos (dist_pos.2 hn)
  have hf : ∃ᶠ n in atTop, dist (g z) b / 2 < dist (g (u n)) b :=
    hz.frequently ((hg.continuousAt.dist continuousAt_const)
      (lt_mem_nhds (half_lt_self (dist_pos.2 hn))))
  have he := hε.eventually (gt_mem_nhds hp)
  obtain ⟨n, hlarge, hnSmall, hnε⟩ := (hf.and_eventually (hsmall.and he)).exists
  exact (not_lt_of_ge (hnε.le.trans hlarge.le)) hnSmall

/-- This version of the Grothendieck sequential selection argument works for
compact spaces that need not be metrizable. -/
theorem exists_seq_pointwise_of_mem_closure_of_separatelyContinuous
    (F : X → Y → ℝ) (hleft : ∀ y, Continuous fun x ↦ F x y)
    (hright : ∀ x, Continuous (F x)) {D : Set X} {x : X} (hx : x ∈ closure D) :
    ∃ a : ℕ → X, (∀ n, a n ∈ D) ∧ ∀ y, Tendsto (fun n ↦ F (a n) y) atTop (𝓝 (F x y)) := by
  classical
  let ε : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hεpos (n : ℕ) : 0 < ε n := pow_pos (by norm_num) n
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hx₀ := approx_from_closure F hleft hx ∅ (hεpos 0)
  let Sample (n : ℕ) (A : Finset X) : Finset Y :=
    (finite_samples F hright A (hεpos n)).choose
  let Pick (n : ℕ) (C : Finset Y) : X :=
    (approx_from_closure F hleft hx C (hεpos n)).choose
  let state : ℕ → X × Finset X × Finset Y := fun n ↦ Nat.rec
    (hx₀.choose, {x, hx₀.choose}, ∅)
    (fun k prev ↦
      let C := prev.2.2 ∪ Sample k prev.2.1
      let a := Pick k C
      (a, insert a prev.2.1, C)) n
  let a (n : ℕ) : X := (state n).1
  let A (n : ℕ) : Finset X := (state n).2.1
  let C (n : ℕ) : Finset Y := (state n).2.2
  have hC (n : ℕ) : C (n + 1) = C n ∪ Sample n (A n) := rfl
  have ha (n : ℕ) : a (n + 1) = Pick n (C (n + 1)) := rfl
  have hA (n : ℕ) : A (n + 1) = insert (a (n + 1)) (A n) := rfl
  have hAmono : Monotone A := monotone_nat_of_le_succ fun n ↦ by
    rw [hA]
    exact Finset.subset_insert _ _
  have hCmono : Monotone C := monotone_nat_of_le_succ fun n ↦ by
    rw [hC]
    exact Finset.subset_union_left
  have hxA (n : ℕ) : x ∈ A n := hAmono (Nat.zero_le n) (Finset.mem_insert_self _ _)
  have haA (n : ℕ) : a n ∈ A n := by
    cases n with
    | zero => exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    | succ n => rw [hA]; exact Finset.mem_insert_self _ _
  refine ⟨a, ?_, fun y ↦ ?_⟩
  · intro n
    cases n with
    | zero => exact hx₀.choose_spec.1
    | succ n =>
      rw [ha]
      exact (approx_from_closure F hleft hx (C (n + 1)) (hεpos n)).choose_spec.1
  have hsample (n : ℕ) := (finite_samples F hright (A n) (hεpos n)).choose_spec y
  let z (n : ℕ) : Y := (hsample n).choose
  have hzC (n : ℕ) : z n ∈ C (n + 1) := by
    rw [hC]
    exact Finset.mem_union_right _ (hsample n).choose_spec.1
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, MapClusterPt z₀ atTop z :=
    exists_clusterPt_of_compactSpace (map z atTop)
  have htest {b : X} (i : ℕ) (hb : b ∈ A i) : F b z₀ = F b y := by
    apply cluster_eq_of_dist_lt hz₀ (hright b) hε
    filter_upwards [eventually_ge_atTop i] with n hin
    rw [dist_comm]
    exact (hsample n).choose_spec.2 b (hAmono hin hb)
  have hxz : F x z₀ = F x y := htest 0 (hxA 0)
  have hcluster (w : X) (hw : MapClusterPt w atTop a) : F w y = F x y := by
    have hsample_equal (i : ℕ) : F w (z i) = F x (z i) := by
      have hshift : MapClusterPt w atTop (a ∘ (fun n : ℕ ↦ n + 1)) ↔
          MapClusterPt w (map (fun n : ℕ ↦ n + 1) atTop) a := mapClusterPt_comp
      have hws : MapClusterPt w atTop (fun n ↦ a (n + 1)) :=
        hshift.2 (by rwa [map_add_atTop_eq_nat])
      apply cluster_eq_of_dist_lt hws (hleft (z i)) hε
      filter_upwards [eventually_ge_atTop i] with n hin
      rw [ha]
      exact (approx_from_closure F hleft hx (C (n + 1)) (hεpos n)).choose_spec.2
        (z i) (hCmono (Nat.succ_le_succ hin) (hzC i))
    have hwz : F w z₀ = F x z₀ :=
      (isClosed_eq (hright w) (hright x)).mem_of_mapClusterPt hz₀
        (Eventually.of_forall hsample_equal)
    have hwy : F w z₀ = F w y :=
      (isClosed_eq (hleft z₀) (hleft y)).mem_of_mapClusterPt hw
        (Eventually.of_forall fun n ↦ htest n (haA n))
    exact hwy.symm.trans (hwz.trans hxz)
  have hnear : Tendsto a atTop (𝓝ˢ { w | F w y = F x y }) :=
    isCompact_univ.tendsto_nhdsSet_of_mapClusterPt (Eventually.of_forall fun _ ↦ mem_univ _)
      fun w _ hw ↦ hcluster w hw
  apply Metric.tendsto_nhds.2
  intro δ hδ
  exact hnear.eventually ((Metric.isOpen_ball.preimage (hleft y)).mem_nhdsSet.2
    fun w (hw : F w y = F x y) ↦ by
      change F w y ∈ Metric.ball (F x y) δ
      rw [hw]
      exact Metric.mem_ball_self hδ)

/-- Integration against a finite measure preserves continuity of the
other variable of a bounded separately continuous real function. -/
theorem continuous_integral_of_separatelyContinuous [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (F : X → Y → ℝ)
    (hleft : ∀ y, Continuous fun x ↦ F x y) (hright : ∀ x, Continuous (F x))
    (M : ℝ) (hM : ∀ x y, ‖F x y‖ ≤ M) :
    Continuous fun x ↦ ∫ y, F x y ∂μ := by
  apply continuous_iff_isClosed.2
  intro K hK
  apply closure_subset_iff_isClosed.1
  intro x hx
  let D := (fun x ↦ ∫ y, F x y ∂μ) ⁻¹' K
  obtain ⟨a, ha, halim⟩ :=
    exists_seq_pointwise_of_mem_closure_of_separatelyContinuous F hleft hright (D := D) hx
  have h := tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ (hright (a n)).aestronglyMeasurable) (integrable_const M)
    (fun n ↦ ae_of_all μ (hM (a n))) (ae_of_all μ halim)
  exact hK.mem_of_tendsto h (Eventually.of_forall ha)

end Selection

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.Core -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/









/-!
# The group ideal and the JdLG projection

The identity of the smallest group ideal determines the reversible and almost
weakly stable parts of every continuous linear action of the semigroup. We
also construct the group ideal from uniqueness of the minimal idempotent in
a compact Hausdorff semigroup with continuous right translations.
-/

section

namespace Mixing.JdLGBridge

/-- A two-sided ideal of a semigroup that is a group for the inherited multiplication. -/
structure GroupIdeal (S : Type*) [Semigroup S] where
  carrier : Set S
  identity : S
  identity_mem : identity ∈ carrier
  mul_mem_left : ∀ a : S, ∀ {b : S}, b ∈ carrier → a * b ∈ carrier
  mul_mem_right : ∀ {a : S}, a ∈ carrier → ∀ b : S, a * b ∈ carrier
  identity_mul : ∀ {a : S}, a ∈ carrier → identity * a = a
  mul_identity : ∀ {a : S}, a ∈ carrier → a * identity = a
  inverse_exists : ∀ {a : S}, a ∈ carrier →
    ∃ b ∈ carrier, b * a = identity ∧ a * b = identity

namespace GroupIdeal

variable {S : Type*} [Semigroup S] (K : GroupIdeal S)

instance : Nonempty K.carrier := ⟨⟨K.identity, K.identity_mem⟩⟩

noncomputable instance : Group K.carrier where
  mul a b := ⟨a.1 * b.1, K.mul_mem_right a.2 b.1⟩
  one := ⟨K.identity, K.identity_mem⟩
  inv a := ⟨(K.inverse_exists a.2).choose, (K.inverse_exists a.2).choose_spec.1⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (K.identity_mul a.2)
  mul_one a := Subtype.ext (K.mul_identity a.2)
  inv_mul_cancel a := Subtype.ext (K.inverse_exists a.2).choose_spec.2.1

@[simp] theorem coe_one : ((1 : K.carrier) : S) = K.identity := rfl

@[simp] theorem coe_mul (a b : K.carrier) : ((a * b : K.carrier) : S) = a.1 * b.1 := rfl

/-- The identity of the group ideal is an idempotent of the ambient semigroup. -/
theorem identity_idempotent : K.identity * K.identity = K.identity :=
  K.identity_mul K.identity_mem

/-- The identity of the group ideal commutes with every ambient element. -/
theorem identity_mul_eq_mul_identity (s : S) : K.identity * s = s * K.identity := by
  calc
    K.identity * s = (K.identity * s) * K.identity :=
      (K.mul_identity (K.mul_mem_right K.identity_mem s)).symm
    _ = K.identity * (s * K.identity) := mul_assoc _ _ _
    _ = s * K.identity := K.identity_mul (K.mul_mem_left s K.identity_mem)

/-- A group has just one idempotent. -/
theorem eq_identity_of_idempotent {a : S} (ha : a ∈ K.carrier) (haa : a * a = a) :
    a = K.identity := by
  obtain ⟨b, hb, hba, _⟩ := K.inverse_exists ha
  calc
    a = K.identity * a := (K.identity_mul ha).symm
    _ = (b * a) * a := by rw [hba]
    _ = b * a := by rw [mul_assoc, haa]
    _ = K.identity := hba

/-- A group ideal is contained in every nonempty two-sided ideal. -/
theorem subset_of_ideal {I : Set S} (hI : I.Nonempty)
    (hleft : ∀ s : S, ∀ {a : S}, a ∈ I → s * a ∈ I)
    (hright : ∀ {a : S}, a ∈ I → ∀ s : S, a * s ∈ I) : K.carrier ⊆ I := by
  obtain ⟨a, ha⟩ := hI
  obtain ⟨b, hb, hba, _⟩ := K.inverse_exists (K.mul_mem_left a K.identity_mem)
  have hidentity : K.identity ∈ I := hba ▸ hleft b (hright ha K.identity)
  intro x hx
  exact K.identity_mul hx ▸ hright hidentity x

/-- Projection onto the group ideal by multiplication by its identity. -/
noncomputable def groupRetraction : S →ₙ* K.carrier where
  toFun s := ⟨K.identity * s, K.mul_mem_right K.identity_mem s⟩
  map_mul' a b := Subtype.ext <| by
    change K.identity * (a * b) = (K.identity * a) * (K.identity * b)
    rw [← mul_assoc, ← mul_assoc (K.identity * a),
      K.mul_identity (K.mul_mem_right K.identity_mem a)]

theorem groupRetraction_surjective : Function.Surjective K.groupRetraction := fun a =>
  ⟨a.1, Subtype.ext (K.identity_mul a.2)⟩

/-- A surjective semigroup homomorphism sends a group ideal to a group ideal. -/
def map {T : Type*} [Semigroup T] (φ : S →ₙ* T) (hφ : Function.Surjective φ) : GroupIdeal T where
  carrier := φ '' K.carrier
  identity := φ K.identity
  identity_mem := ⟨K.identity, K.identity_mem, rfl⟩
  mul_mem_left := by
    rintro t _ ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := hφ t
    exact ⟨a * b, K.mul_mem_left a hb, φ.map_mul a b⟩
  mul_mem_right := by
    rintro _ ⟨a, ha, rfl⟩ t
    obtain ⟨b, rfl⟩ := hφ t
    exact ⟨a * b, K.mul_mem_right ha b, φ.map_mul a b⟩
  identity_mul := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← map_mul, K.identity_mul ha]
  mul_identity := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← map_mul, K.mul_identity ha]
  inverse_exists := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba, hab⟩ := K.inverse_exists ha
    exact ⟨φ b, ⟨b, hb, rfl⟩,
      by rw [← map_mul, hba], by rw [← map_mul, hab]⟩

end GroupIdeal

/-- Minimality in the usual order on idempotents, `f ≤ e` when `fe = ef = f`. -/
def IsMinimalIdempotent {S : Type*} [Semigroup S] (e : S) : Prop :=
  e * e = e ∧ ∀ f : S, f * f = f → f * e = f → e * f = f → f = e

theorem GroupIdeal.isMinimalIdempotent_identity {S : Type*} [Semigroup S] (K : GroupIdeal S) :
    IsMinimalIdempotent K.identity := by
  refine ⟨K.identity_idempotent, fun f hff hfe _ => ?_⟩
  apply K.eq_identity_of_idempotent _ hff
  exact hfe ▸ K.mul_mem_left f K.identity_mem

theorem GroupIdeal.eq_identity_of_isMinimalIdempotent {S : Type*} [Semigroup S]
    (K : GroupIdeal S) {f : S} (hf : IsMinimalIdempotent f) : f = K.identity := by
  have hff : (K.identity * f) * (K.identity * f) = K.identity * f := by
    have h := congrArg (fun a : K.carrier => (a : S)) (K.groupRetraction.map_mul f f)
    exact h.symm.trans (congrArg (K.identity * ·) hf.1)
  have hid : K.identity * f = K.identity :=
    K.eq_identity_of_idempotent (K.mul_mem_right K.identity_mem f) hff
  exact (hf.2 K.identity K.identity_idempotent hid
    ((K.identity_mul_eq_mul_identity f).symm.trans hid)).symm

section CompactSemigroup

variable {S : Type*} [Semigroup S]

/-- A subset stable under multiplication on the left by every ambient element. -/
def LeftIdeal (L : Set S) : Prop :=
  ∀ a : S, ∀ ⦃b : S⦄, b ∈ L → a * b ∈ L

/-- A nonempty left ideal that is minimal among nonempty left ideals. -/
def MinimalLeftIdeal (L : Set S) : Prop :=
  L.Nonempty ∧ LeftIdeal L ∧
    ∀ V : Set S, V.Nonempty → LeftIdeal V → V ⊆ L → V = L

theorem principal_leftIdeal (x : S) : LeftIdeal (Set.range (· * x)) := by
  intro a b hb
  obtain ⟨c, rfl⟩ := hb
  exact ⟨a * c, mul_assoc a c x⟩

theorem principal_eq_of_minimalLeftIdeal {L : Set S} (hL : MinimalLeftIdeal L)
    {x : S} (hx : x ∈ L) : Set.range (· * x) = L := by
  let : Nonempty S := ⟨x⟩
  apply hL.2.2 _ (Set.range_nonempty _) (principal_leftIdeal x)
  rintro _ ⟨y, rfl⟩
  exact hL.2.1 y hx

theorem minimalLeftIdeal_image {L : Set S} (hL : MinimalLeftIdeal L) (s : S) :
    MinimalLeftIdeal ((· * s) '' L) := by
  refine ⟨hL.1.image _, ?_, ?_⟩
  · intro a b hb
    obtain ⟨c, hc, rfl⟩ := hb
    exact ⟨a * c, hL.2.1 a hc, mul_assoc a c s⟩
  · intro V hV hVleft hVL
    let U : Set S := {x ∈ L | x * s ∈ V}
    have hU : U.Nonempty := by
      obtain ⟨v, hv⟩ := hV
      obtain ⟨x, hx, rfl⟩ := hVL hv
      exact ⟨x, hx, hv⟩
    have hUleft : LeftIdeal U := by
      intro a y hy
      exact ⟨hL.2.1 a hy.1, (mul_assoc a y s).symm ▸ hVleft a hy.2⟩
    have hUL : U = L := hL.2.2 U hU hUleft fun _ h => h.1
    refine le_antisymm hVL ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ U := hUL.symm ▸ hx
    exact hxU.2

theorem exists_compact_minimalLeftIdeal [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [Nonempty S]
    (hcont : ∀ s : S, Continuous (· * s)) :
    ∃ L : Set S, IsCompact L ∧ MinimalLeftIdeal L := by
  let P : Set (Set S) := {L | IsClosed L ∧ L.Nonempty ∧ LeftIdeal L}
  have hmin : ∃ L, Minimal (· ∈ P) L := by
    refine zorn_superset _ fun C hCP hC => ?_
    refine ⟨⋂₀ C, ⟨isClosed_sInter fun L hL => (hCP hL).1, ?_, ?_⟩,
      fun L hL => Set.sInter_subset_of_mem hL⟩
    · obtain rfl | hCnonempty := C.eq_empty_or_nonempty
      · rw [Set.sInter_empty]
        exact Set.univ_nonempty
      convert
        @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ _ _ hCnonempty.coe_sort
          ((↑) : C → Set S) ?_ ?_ ?_ ?_
      · exact Set.sInter_eq_iInter
      · exact DirectedOn.directed_val (IsChain.directedOn hC.symm)
      · exact fun L => (hCP L.2).2.1
      · exact fun L => (hCP L.2).1.isCompact
      · exact fun L => (hCP L.2).1
    · exact fun a _ hb => Set.mem_sInter.mpr fun L hL =>
        (hCP hL).2.2 a (Set.mem_sInter.mp hb L hL)
  obtain ⟨L, hL⟩ := hmin
  refine ⟨L, hL.prop.1.isCompact, hL.prop.2.1, hL.prop.2.2, ?_⟩
  intro V hV hVleft hVL
  obtain ⟨v, hv⟩ := hV
  have hsubset : Set.range (· * v) ⊆ V := by
    rintro _ ⟨w, rfl⟩
    exact hVleft w hv
  have hEq : Set.range (· * v) = L := hL.eq_of_subset
    ⟨(isCompact_range (hcont v)).isClosed, Set.range_nonempty _, principal_leftIdeal v⟩
    (hsubset.trans hVL)
  exact le_antisymm hVL (hEq ▸ hsubset)

theorem isMinimalIdempotent_of_mem_minimalLeftIdeal {L : Set S}
    (hL : MinimalLeftIdeal L) {e : S} (he : e ∈ L) (heid : e * e = e) :
    IsMinimalIdempotent e := by
  refine ⟨heid, fun f hff hfe hef => ?_⟩
  have hf : f ∈ L := hfe ▸ hL.2.1 f he
  have he' : e ∈ Set.range (· * f) := (principal_eq_of_minimalLeftIdeal hL hf).symm ▸ he
  obtain ⟨a, ha⟩ := he'
  change a * f = e at ha
  calc
    f = e * f := hef.symm
    _ = (a * f) * f := by rw [ha]
    _ = a * f := by rw [mul_assoc, hff]
    _ = e := ha

variable [TopologicalSpace S] [T2Space S]

private theorem unique_idempotent_mem_minimalLeftIdeal {e : S}
    (hcont : ∀ s : S, Continuous (· * s))
    (heUnique : ∀ f : S, IsMinimalIdempotent f → f = e)
    {L : Set S} (hcompact : IsCompact L) (hL : MinimalLeftIdeal L) : e ∈ L := by
  obtain ⟨f, hf, hff⟩ := exists_idempotent_in_compact_subsemigroup hcont L hL.1 hcompact
    (fun a _ _ hb => hL.2.1 a hb)
  exact heUnique f (isMinimalIdempotent_of_mem_minimalLeftIdeal hL hf hff) ▸ hf

variable [CompactSpace S]

/-- In a compact Hausdorff semigroup with continuous right translations,
uniqueness of the minimal idempotent gives a compact group ideal. -/
theorem exists_compact_groupIdeal_of_existsUnique_minimalIdempotent
    (hcont : ∀ s : S, Continuous (· * s)) (h : ∃! e : S, IsMinimalIdempotent e) :
    ∃ K : GroupIdeal S, IsCompact K.carrier := by
  obtain ⟨e, he, heUnique⟩ := h
  let : Nonempty S := ⟨e⟩
  obtain ⟨L, hcompact, hL⟩ := exists_compact_minimalLeftIdeal hcont
  have heL := unique_idempotent_mem_minimalLeftIdeal hcont heUnique hcompact hL
  have hprincipal := principal_eq_of_minimalLeftIdeal hL heL
  have image_eq (s : S) : (· * s) '' L = L := by
    have hmin := minimalLeftIdeal_image hL s
    have he' := unique_idempotent_mem_minimalLeftIdeal hcont heUnique
      (hcompact.image (hcont s)) hmin
    exact (principal_eq_of_minimalLeftIdeal hmin he').symm.trans hprincipal
  have hrightId {a : S} (ha : a ∈ L) : a * e = a := by
    have ha' : a ∈ Set.range (· * e) := hprincipal.symm ▸ ha
    obtain ⟨x, rfl⟩ := ha'
    rw [mul_assoc, he.1]
  have inv_pair {a : S} (ha : a ∈ L) : ∃ b ∈ L, b * a = e ∧ a * b = e := by
    have he' : e ∈ (· * a) '' L := (image_eq a).symm ▸ heL
    obtain ⟨b, hb, hba⟩ := he'
    change b * a = e at hba
    refine ⟨b, hb, hba, heUnique _ (isMinimalIdempotent_of_mem_minimalLeftIdeal hL
      (hL.2.1 a hb) ?_)⟩
    rw [mul_assoc, ← mul_assoc b a b, hba, ← mul_assoc, hrightId ha]
  refine ⟨⟨L, e, heL, hL.2.1, ?_, ?_, @hrightId, @inv_pair⟩, hcompact⟩
  · intro a ha s
    exact image_eq s ▸ (show a * s ∈ (· * s) '' L from ⟨a, ha, rfl⟩)
  · intro a ha
    obtain ⟨b, _, hba, hab⟩ := inv_pair ha
    rw [← hab, mul_assoc, hba, hrightId ha]

/-- The minimal-idempotent criterion for a compact group ideal. -/
theorem exists_compact_groupIdeal_iff_existsUnique_minimalIdempotent
    (hcont : ∀ s : S, Continuous (· * s)) :
    (∃ K : GroupIdeal S, IsCompact K.carrier) ↔ ∃! e : S, IsMinimalIdempotent e := by
  refine ⟨?_, exists_compact_groupIdeal_of_existsUnique_minimalIdempotent hcont⟩
  rintro ⟨K, _⟩
  exact ⟨K.identity, K.isMinimalIdempotent_identity,
    fun _ h => K.eq_identity_of_isMinimalIdempotent h⟩

/-- A nonempty compact commutative semigroup has a unique minimal idempotent. -/
theorem existsUnique_minimalIdempotent_of_commutative [Nonempty S]
    (hcont : ∀ s : S, Continuous (· * s)) (hcomm : ∀ a b : S, a * b = b * a) :
    ∃! e : S, IsMinimalIdempotent e := by
  obtain ⟨L, hcompact, hL⟩ := exists_compact_minimalLeftIdeal hcont
  obtain ⟨e, he, hee⟩ := exists_idempotent_in_compact_subsemigroup hcont L hL.1 hcompact
    (fun a _ _ hb => hL.2.1 a hb)
  have hmin := isMinimalIdempotent_of_mem_minimalLeftIdeal hL he hee
  refine ⟨e, hmin, fun f hf => ?_⟩
  have hfe : (f * e) * e = f * e := by rw [mul_assoc, hee]
  have hef : (f * e) * f = f * e := by
    rw [mul_assoc, hcomm e f, ← mul_assoc, hf.1]
  have hff : (f * e) * (f * e) = f * e := by rw [← mul_assoc, hef, hfe]
  have hEqE := hmin.2 (f * e) hff hfe ((hcomm e (f * e)).trans hfe)
  have hEqF := hf.2 (f * e) hff hef ((hcomm f (f * e)).trans hef)
  exact hEqF.symm.trans hEqE

end CompactSemigroup

section Operators

variable {S 𝕜 E : Type*} [Semigroup S] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Equation (1), expressed for the semigroup acting by bounded operators. -/
def IsReversible (ρ : S →ₙ* (E →L[𝕜] E)) (x : E) : Prop :=
  ∀ a : S, ∃ b : S, ρ b (ρ a x) = x

/-- Equation (1)'s almost weakly stable part, expressed using the operator closure. -/
def IsAlmostWeaklyStable (ρ : S →ₙ* (E →L[𝕜] E)) (x : E) : Prop :=
  ∃ a : S, ρ a x = 0

variable (K : GroupIdeal S) (ρ : S →ₙ* (E →L[𝕜] E))

/-- The JdLG projection is the action of the group-ideal identity. -/
def GroupIdeal.projection : E →L[𝕜] E := ρ K.identity

theorem GroupIdeal.projection_apply_apply (x : E) : K.projection ρ (K.projection ρ x) =
    K.projection ρ x := by
  change (ρ K.identity * ρ K.identity) x = ρ K.identity x
  rw [← map_mul, K.identity_idempotent]

theorem GroupIdeal.projection_commutes (s : S) (x : E) :
    K.projection ρ (ρ s x) = ρ s (K.projection ρ x) := by
  change (ρ K.identity * ρ s) x = (ρ s * ρ K.identity) x
  rw [← map_mul, ← map_mul, K.identity_mul_eq_mul_identity]

theorem GroupIdeal.reversible_iff_fixed (x : E) :
    IsReversible ρ x ↔ K.projection ρ x = x := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h K.identity
    calc
      K.projection ρ x = K.projection ρ (ρ b (K.projection ρ x)) :=
        congrArg (K.projection ρ) hb.symm
      _ = ρ b (K.projection ρ (K.projection ρ x)) := K.projection_commutes ρ b _
      _ = x := by rw [K.projection_apply_apply]; exact hb
  · intro hx a
    obtain ⟨b, hb, hba, _⟩ := K.inverse_exists (K.mul_mem_right K.identity_mem a)
    refine ⟨b, ?_⟩
    change (ρ b * ρ a) x = x
    have hb' : b * a = K.identity := by rwa [← mul_assoc, K.mul_identity hb] at hba
    rw [← map_mul, hb']
    exact hx

theorem GroupIdeal.stable_iff_projection_eq_zero (x : E) :
    IsAlmostWeaklyStable ρ x ↔ K.projection ρ x = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, _, hba, _⟩ := K.inverse_exists (K.mul_mem_right K.identity_mem a)
    change ρ K.identity x = 0
    rw [← hba, map_mul, map_mul]
    change ρ b (ρ K.identity (ρ a x)) = 0
    simp [ha]
  · exact fun h => ⟨K.identity, h⟩

theorem GroupIdeal.projection_isIdempotentElem :
    IsIdempotentElem (K.projection ρ).toLinearMap := by
  change (K.projection ρ).toLinearMap * (K.projection ρ).toLinearMap =
    (K.projection ρ).toLinearMap
  ext x
  exact K.projection_apply_apply ρ x

/-- The reversible part is the image of the projection. -/
theorem GroupIdeal.reversible_iff_mem_range (x : E) :
    IsReversible ρ x ↔ x ∈ LinearMap.range (K.projection ρ).toLinearMap := by
  exact (K.reversible_iff_fixed ρ x).trans
    (LinearMap.IsIdempotentElem.mem_range_iff (K.projection_isIdempotentElem ρ)).symm

/-- The almost weakly stable part is the kernel of the projection. -/
theorem GroupIdeal.stable_iff_mem_ker (x : E) :
    IsAlmostWeaklyStable ρ x ↔ x ∈ LinearMap.ker (K.projection ρ).toLinearMap :=
  (K.stable_iff_projection_eq_zero ρ x).trans LinearMap.mem_ker.symm

/-- The reversible range and the almost weakly stable kernel are complementary. -/
theorem GroupIdeal.range_isCompl_ker :
    IsCompl (LinearMap.range (K.projection ρ).toLinearMap)
      (LinearMap.ker (K.projection ρ).toLinearMap) :=
  LinearMap.IsIdempotentElem.isCompl (K.projection_isIdempotentElem ρ)

/-- The reversible range is a closed subspace of the Banach space. -/
theorem GroupIdeal.isClosed_range_projection :
    IsClosed (LinearMap.range (K.projection ρ).toLinearMap : Set E) := by
  have hEq : (LinearMap.range (K.projection ρ).toLinearMap : Set E) =
      {x | K.projection ρ x = x} := by
    ext x
    exact LinearMap.IsIdempotentElem.mem_range_iff (K.projection_isIdempotentElem ρ)
  rw [hEq]
  exact isClosed_eq (K.projection ρ).continuous continuous_id

/-- The stable kernel is a closed subspace of the Banach space. -/
theorem GroupIdeal.isClosed_ker_projection :
    IsClosed (LinearMap.ker (K.projection ρ).toLinearMap : Set E) := by
  change IsClosed {x | K.projection ρ x = 0}
  exact isClosed_eq (K.projection ρ).continuous continuous_const

/-- The projection and its complementary projection give the two components of a vector. -/
theorem GroupIdeal.projection_splitting (x : E) :
    IsReversible ρ (K.projection ρ x) ∧
    IsAlmostWeaklyStable ρ (x - K.projection ρ x) ∧
    x = K.projection ρ x + (x - K.projection ρ x) := by
  refine ⟨(K.reversible_iff_fixed ρ _).mpr (K.projection_apply_apply ρ x), ?_, ?_⟩
  · apply (K.stable_iff_projection_eq_zero ρ _).mpr
    rw [map_sub, K.projection_apply_apply, sub_self]
  · rw [add_comm, sub_add_cancel]

/-- The projection intertwines under a quotient homomorphism on the acting semigroups. -/
theorem GroupIdeal.projection_intertwines {T F : Type*} [Semigroup T] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (φ : S →ₙ* T) (hφ : Function.Surjective φ)
    (τ : T →ₙ* (F →L[𝕜] F)) (f : E →L[𝕜] F)
    (hf : ∀ s x, τ (φ s) (f x) = f (ρ s x)) (x : E) :
    (K.map φ hφ).projection τ (f x) = f (K.projection ρ x) := hf K.identity x

/-- The range and kernel identities of Theorem 2.3(ii), given the induced surjective homomorphism
on the acting semigroups. -/
theorem GroupIdeal.projection_range_kernel_map {T F : Type*} [Semigroup T]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (φ : S →ₙ* T) (hφ : Function.Surjective φ)
    (τ : T →ₙ* (F →L[𝕜] F)) (f : E →L[𝕜] F) (hfSurj : Function.Surjective f)
    (hf : ∀ s x, τ (φ s) (f x) = f (ρ s x)) :
    (LinearMap.range (K.projection ρ).toLinearMap).map f.toLinearMap =
        LinearMap.range ((K.map φ hφ).projection τ).toLinearMap ∧
      (LinearMap.ker (K.projection ρ).toLinearMap).map f.toLinearMap =
        LinearMap.ker ((K.map φ hφ).projection τ).toLinearMap := by
  have hP := K.projection_intertwines ρ φ hφ τ f hf
  constructor
  · ext z
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨f y, hP y⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hfSurj y
      exact ⟨K.projection ρ x, ⟨x, rfl⟩, (hP x).symm⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (K.map φ hφ).projection τ (f x) = 0
      rw [hP, show K.projection ρ x = 0 from hx, map_zero]
    · intro hz
      obtain ⟨x, rfl⟩ := hfSurj z
      refine ⟨x - K.projection ρ x, ?_, ?_⟩
      · change K.projection ρ (x - K.projection ρ x) = 0
        rw [map_sub, K.projection_apply_apply, sub_self]
      · change f (x - K.projection ρ x) = f x
        rw [map_sub, ← hP, show (K.map φ hφ).projection τ (f x) = 0 from hz, sub_zero]

end Operators

section WeakOperator

variable {S 𝕜 E : Type*} [Semigroup S] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The given representation viewed in the weak operator topology. -/
def weakRepresentation (π : S →ₙ* (E →L[𝕜] E)) : S →ₙ* (E →WOT[𝕜] E) :=
  ContinuousLinearMapWOT.ringEquiv.symm.toMulHom.comp π

/-- The weak operator closure of the represented semigroup. -/
def weakOperatorClosure (π : S →ₙ* (E →L[𝕜] E)) : Subsemigroup (E →WOT[𝕜] E) :=
  (weakRepresentation π).srange.topologicalClosure

/-- The action of the operator closure, returning ordinary continuous linear maps. -/
def closureAction (π : S →ₙ* (E →L[𝕜] E)) : (weakOperatorClosure π) →ₙ* (E →L[𝕜] E) :=
  ContinuousLinearMapWOT.ringEquiv.toMulHom.comp (MulMemClass.subtype (weakOperatorClosure π))

/-- The original semigroup maps into its weak operator closure with dense image. -/
def closureInclusion (π : S →ₙ* (E →L[𝕜] E)) : S →ₙ* weakOperatorClosure π :=
  (weakRepresentation π).codRestrict (weakOperatorClosure π) fun s => subset_closure ⟨s, rfl⟩

@[simp] theorem closureAction_inclusion (π : S →ₙ* (E →L[𝕜] E)) (s : S) :
    closureAction π (closureInclusion π s) = π s := rfl

theorem denseRange_closureInclusion (π : S →ₙ* (E →L[𝕜] E)) :
    DenseRange (closureInclusion π) := by
  intro a
  rw [closure_subtype, ← Set.range_comp]
  exact a.2

/-- The paper's JdLG-admissibility condition on the weak operator closure. -/
def IsJdLGAdmissible (π : S →ₙ* (E →L[𝕜] E)) : Prop :=
  IsCompact (weakOperatorClosure π : Set (E →WOT[𝕜] E)) ∧
    ∃! e : weakOperatorClosure π, IsMinimalIdempotent e

variable [SeparatingDual 𝕜 E]

/-- The weak operator closure of an admissible representation has a compact group ideal. -/
theorem exists_groupIdeal_of_admissible {π : S →ₙ* (E →L[𝕜] E)} (hπ : IsJdLGAdmissible π) :
    ∃ K : GroupIdeal (weakOperatorClosure π), IsCompact K.carrier := by
  let : CompactSpace (weakOperatorClosure π) := isCompact_iff_compactSpace.mp hπ.1
  exact exists_compact_groupIdeal_of_existsUnique_minimalIdempotent
    continuous_mul_const hπ.2

/-- Almost weak stability means that zero belongs to the weak closure of the original orbit. -/
theorem stable_iff_zero_mem_weakOrbitClosure {π : S →ₙ* (E →L[𝕜] E)}
    (hcompact : IsCompact (weakOperatorClosure π : Set (E →WOT[𝕜] E))) (x : E) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      (0 : WeakSpace 𝕜 E) ∈ closure (Set.range fun s : S => toWeakSpace 𝕜 E (π s x)) := by
  let evaluation : (E →WOT[𝕜] E) → WeakSpace 𝕜 E := fun a => toWeakSpace 𝕜 E (a x)
  have hEval : Continuous evaluation := WeakBilin.continuous_of_continuous_eval _
    fun y => ContinuousLinearMapWOT.continuous_dual_apply x y
  have hImage : evaluation '' (weakOperatorClosure π : Set (E →WOT[𝕜] E)) =
      closure (Set.range fun s : S => toWeakSpace 𝕜 E (π s x)) := by
    apply le_antisymm
    · have hEvalRange : evaluation '' Set.range (weakRepresentation π) =
          Set.range (fun s : S => toWeakSpace 𝕜 E (π s x)) := by
        rw [← Set.range_comp]
        rfl
      change evaluation '' closure (Set.range (weakRepresentation π)) ⊆ _
      rw [← hEvalRange]
      exact image_closure_subset_closure_image hEval
    · apply closure_minimal _ (hcompact.image hEval).isClosed
      rintro _ ⟨s, rfl⟩
      exact ⟨weakRepresentation π s, (closureInclusion π s).2, rfl⟩
  rw [← hImage]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.1, a.2, (congrArg (toWeakSpace 𝕜 E) ha).trans (map_zero _)⟩
  · rintro ⟨a, ha, hz⟩
    exact ⟨⟨a, ha⟩, (toWeakSpace 𝕜 E).injective (hz.trans (map_zero _).symm)⟩

/-- The commutative case of Theorem 1.2(i). Weak compactness of the operator closure suffices. -/
theorem admissible_of_commutative [Nonempty S] {π : S →ₙ* (E →L[𝕜] E)}
    (hcompact : IsCompact (weakOperatorClosure π : Set (E →WOT[𝕜] E)))
    (hcomm : ∀ a b : S, π a * π b = π b * π a) : IsJdLGAdmissible π := by
  let : CompactSpace (weakOperatorClosure π) := isCompact_iff_compactSpace.mp hcompact
  let : Nonempty (weakOperatorClosure π) := ⟨⟨weakRepresentation π (Classical.arbitrary S),
    subset_closure ⟨Classical.arbitrary S, rfl⟩⟩⟩
  have : IsMulCommutative (weakRepresentation π).srange := by
    apply IsMulCommutative.of_setLike_mul_comm
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    apply ContinuousLinearMapWOT.ringEquiv.injective
    rw [map_mul, map_mul]
    exact hcomm a b
  let : IsMulCommutative (weakOperatorClosure π) := inferInstanceAs
    (IsMulCommutative (weakRepresentation π).srange.topologicalClosure)
  exact ⟨hcompact, existsUnique_minimalIdempotent_of_commutative continuous_mul_const
    (fun a b => mul_comm' a b)⟩

/-- The JdLG decomposition for a relatively weakly compact, admissible representation.
The projection belongs to the weak operator closure, commutes with that closure,
and identifies the two spaces of equation (1) as its range and kernel. -/
theorem decomposition_of_admissible {π : S →ₙ* (E →L[𝕜] E)} (hπ : IsJdLGAdmissible π) :
    ∃ e : weakOperatorClosure π,
      IsMinimalIdempotent e ∧
      (∀ a : weakOperatorClosure π, e * a = a * e) ∧
      IsCompl (LinearMap.range (closureAction π e).toLinearMap)
        (LinearMap.ker (closureAction π e).toLinearMap) ∧
      (∀ x : E, IsReversible (closureAction π) x ↔
        x ∈ LinearMap.range (closureAction π e).toLinearMap) ∧
      ∀ x : E, IsAlmostWeaklyStable (closureAction π) x ↔
        x ∈ LinearMap.ker (closureAction π e).toLinearMap := by
  obtain ⟨K, _⟩ := exists_groupIdeal_of_admissible hπ
  exact ⟨K.identity, K.isMinimalIdempotent_identity, K.identity_mul_eq_mul_identity,
    K.range_isCompl_ker _, K.reversible_iff_mem_range _, K.stable_iff_mem_ker _⟩


end WeakOperator

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.Stable -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/







/-!
# Haar coefficients on the almost weakly stable part

Lemma 4.1 of Barthmann, Farhangi and Kuznetsova, arXiv:2509.24003v3, uses the
compact group ideal of the weakly almost periodic compactification. This file
proves the coefficient criterion on a compact group ideal using normalized Haar
measure and continuous matrix coefficients.
-/

section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators

namespace Mixing.JdLGBridge

section CompactGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Haar measure normalized to give the whole compact group mass one. -/
noncomputable def normalizedHaar : Measure G :=
  Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

instance : (normalizedHaar G).IsHaarMeasure := by
  unfold normalizedHaar
  infer_instance

instance : IsProbabilityMeasure (normalizedHaar G) where
  measure_univ := by
    unfold normalizedHaar
    exact Measure.haarMeasure_self

end CompactGroup

section InvariantMeasure

variable {S G : Type*} [Semigroup S] [TopologicalSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S]
  [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The retraction onto the compact group ideal transports every left-invariant probability
to a full-support left-invariant probability on the group. Joint continuity of multiplication
is unnecessary for this transfer. -/
theorem exists_fullSupportProbability_groupIdeal (i : G →ₙ* S) (hi : Continuous i)
    (hinjective : Function.Injective i) (hleft : ∀ s : S, Continuous (fun t => s * t))
    (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s) (μ : Measure S)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    ∃ ν : Measure G, IsProbabilityMeasure ν ∧ Measure.IsMulLeftInvariant ν ∧
      ν.IsOpenPosMeasure ∧ μ = ν.map i := by
  have hembedding := (hi.isClosedEmbedding hinjective).isEmbedding
  let p : S → G := fun s => (habsorb s).choose
  have hpi (s : S) : i (p s) = i 1 * s := (habsorb s).choose_spec
  have hp : Continuous p := by
    apply hembedding.continuous_iff.mpr
    rw [show i ∘ p = fun s => i 1 * s from funext hpi]
    exact hleft (i 1)
  have hgleft (g : G) : Continuous (fun t : G => g * t) := by
    apply hembedding.continuous_iff.mpr
    change Continuous (fun t : G => i (g * t))
    simpa only [map_mul, Function.comp_def] using (hleft (i g)).comp hi
  let ν : Measure G := μ.map p
  have hνprobability : IsProbabilityMeasure ν := by
    unfold ν
    infer_instance
  have hνinvariant : Measure.IsMulLeftInvariant ν := ⟨fun g => by
    have heq : (g * ·) ∘ p = p ∘ (i g * ·) := by
      funext s
      apply hinjective
      change i (g * p s) = i (p (i g * s))
      rw [map_mul, hpi, hpi, ← mul_assoc, ← map_mul, mul_one, ← mul_assoc, ← map_mul, one_mul]
    unfold ν
    rw [Measure.map_map (hgleft g).measurable hp.measurable, heq,
      ← Measure.map_map hp.measurable (hleft (i g)).measurable,
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
  have hνfullSupport : ν.IsOpenPosMeasure := by
    constructor
    intro U hU hnonempty hzero
    obtain ⟨u, hu⟩ := hnonempty
    let cover : G → Set G := fun g => (g * ·) ⁻¹' U
    have hcover : (univ : Set G) ⊆ ⋃ g, cover g := by
      intro t _
      apply mem_iUnion.mpr
      exact ⟨u * t⁻¹, by simpa [cover, mul_assoc] using hu⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover cover
      (fun g => hU.preimage (hgleft g)) hcover
    have hnull (g : G) : ν (cover g) = 0 := by
      rw [show ν (cover g) = (ν.map (g * ·)) U from
        (Measure.map_apply (hgleft g).measurable hU.measurableSet).symm,
        hνinvariant.map_mul_left_eq_self g, hzero]
    have hle : ν univ ≤ 0 := calc
      ν univ ≤ ν (⋃ g ∈ F, cover g) := measure_mono hF
      _ ≤ ∑ g ∈ F, ν (cover g) := measure_biUnion_finset_le _ _
      _ = 0 := by simp only [hnull, Finset.sum_const_zero]
    simp [hνprobability.measure_univ] at hle
  refine ⟨ν, hνprobability, hνinvariant, hνfullSupport, ?_⟩
  unfold ν
  rw [Measure.map_map hi.measurable hp.measurable,
    show i ∘ p = (i 1 * ·) from funext hpi, Measure.IsMulLeftInvariant.map_mul_left_eq_self]

/-- If the compact ideal is a topological group, an invariant probability is the pushforward
of its normalized Haar measure. -/
theorem leftInvariantProbability_eq_groupIdealHaar [IsTopologicalGroup G]
    (i : G →ₙ* S) (hi : Continuous i) (hinjective : Function.Injective i)
    (hleft : ∀ s : S, Continuous (fun t => s * t)) (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (μ : Measure S) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    μ = (normalizedHaar G).map i := by
  obtain ⟨ν, hνprobability, hνinvariant, _, hμ⟩ :=
    exists_fullSupportProbability_groupIdeal i hi hinjective hleft habsorb μ
  have : ν.IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior ν univ isCompact_univ
      (by simp) (by simp) (by simp)
  have hν : ν = normalizedHaar G := Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν _
  rwa [← hν]

end InvariantMeasure

section Annihilator

variable {S G E : Type*} [Semigroup S] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A vector killed by one semigroup element is killed by the identity of the group ideal.
The range condition is the absorption used in this implication. -/
theorem exists_annihilator_iff_group_identity (i : G →ₙ* S) (ρ : S →ₙ* (E →L[ℂ] E))
    (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s) (x : E) :
    (∃ s : S, ρ s x = 0) ↔ ρ (i 1) x = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨g, hg⟩ := habsorb s
    have hzero : ρ (i g) x = 0 := by
      rw [hg, map_mul]
      change ρ (i 1) (ρ s x) = 0
      rw [hs, map_zero]
    have heq : ρ (i (g⁻¹ * g)) x = ρ (i g⁻¹) (ρ (i g) x) := by
      simp only [map_mul]; rfl
    rw [inv_mul_cancel, hzero, map_zero] at heq
    exact heq
  · intro hx
    exact ⟨i 1, hx⟩

end Annihilator

section Coefficients

variable {S G E : Type*} [Semigroup S] [Group G] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Haar integral of a power of the norm of a scalar coefficient. -/
noncomputable def haarCoefficientMoment [IsTopologicalGroup G]
    (i : G →ₙ* S) (ρ : S →ₙ* (E →L[ℂ] E))
    (x : E) (f : StrongDual ℂ E) (p : ℝ) : ℝ :=
  ∫ g, ‖f (ρ (i g) x)‖ ^ p ∂normalizedHaar G

/-- For a weakly continuous orbit on the group ideal, the moment at any positive power for a
full-support measure vanishes exactly when the identity of the group ideal kills the vector. -/
theorem fullSupportCoefficientMoments_eq_zero_iff (i : G →ₙ* S) (ρ : S →ₙ* (E →L[ℂ] E))
    (x : E) (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun g => f (ρ (i g) x)))
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    {p : ℝ} (hp : 0 < p) :
    (∀ f : StrongDual ℂ E, (∫ g, ‖f (ρ (i g) x)‖ ^ p ∂ν) = 0) ↔ ρ (i 1) x = 0 := by
  constructor
  · intro h
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
    intro f
    let integrand : G → ℝ := fun g => ‖f (ρ (i g) x)‖ ^ p
    have hcont : Continuous integrand := (hcontinuous f).norm.rpow_const (fun _ => Or.inr hp.le)
    have hnneg : 0 ≤ integrand := fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have haezero := (integral_eq_zero_iff_of_nonneg hnneg
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp (h f)
    have heq := (hcont.ae_eq_iff_eq ν continuous_zero).mp haezero
    have hone : ‖f (ρ (i 1) x)‖ ^ p = 0 := congrFun heq 1
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp.ne').mp hone)
  · intro h f
    have hzero (g : G) : ρ (i g) x = 0 := by
      have heq : ρ (i (g * 1)) x = ρ (i g) (ρ (i 1) x) := by simp only [map_mul]; rfl
      rw [mul_one, h, map_zero] at heq
      exact heq
    simp [hzero, Real.zero_rpow hp.ne']

/-- The equivalence specialized to normalized Haar measure on a compact topological group. -/
theorem haarCoefficientMoments_eq_zero_iff [IsTopologicalGroup G]
    (i : G →ₙ* S) (ρ : S →ₙ* (E →L[ℂ] E))
    (x : E) (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun g => f (ρ (i g) x)))
    {p : ℝ} (hp : 0 < p) :
    (∀ f : StrongDual ℂ E, haarCoefficientMoment i ρ x f p = 0) ↔ ρ (i 1) x = 0 :=
  fullSupportCoefficientMoments_eq_zero_iff i ρ x hcontinuous (normalizedHaar G) hp

/-- The three clauses of the Haar coefficient criterion, on the compact group ideal of a
semigroup of operators. In particular, vanishing for one common positive power suffices. -/
theorem almostWeaklyStable_iff_haarCoefficientMoments [IsTopologicalGroup G] (i : G →ₙ* S)
    (ρ : S →ₙ* (E →L[ℂ] E)) (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (x : E) (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun g => f (ρ (i g) x))) :
    ((∃ s : S, ρ s x = 0) ↔ ∀ p : ℝ, 0 < p → ∀ f : StrongDual ℂ E,
        haarCoefficientMoment i ρ x f p = 0) ∧
      ((∃ s : S, ρ s x = 0) ↔ ∃ p : ℝ, 0 < p ∧ ∀ f : StrongDual ℂ E,
        haarCoefficientMoment i ρ x f p = 0) := by
  have hannihilator := exists_annihilator_iff_group_identity i ρ habsorb x
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hx p hp
    exact (haarCoefficientMoments_eq_zero_iff i ρ x hcontinuous hp).2 (hannihilator.1 hx)
  · intro h
    exact hannihilator.2 ((haarCoefficientMoments_eq_zero_iff i ρ x hcontinuous zero_lt_one).1
      (h 1 zero_lt_one))
  · intro hx
    exact ⟨1, zero_lt_one, (haarCoefficientMoments_eq_zero_iff i ρ x hcontinuous zero_lt_one).2
      (hannihilator.1 hx)⟩
  · rintro ⟨p, hp, h⟩
    exact hannihilator.2 ((haarCoefficientMoments_eq_zero_iff i ρ x hcontinuous hp).1 h)

/-- The almost weak stability criterion for any left-invariant probability on the compact
semigroup, expressed through its scalar matrix coefficients. -/
theorem almostWeaklyStable_iff_invariantProbabilityMoments
    [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    (i : G →ₙ* S) (hi : Continuous i) (hinjective : Function.Injective i)
    (hleft : ∀ s : S, Continuous (fun t => s * t)) (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (ρ : S →ₙ* (E →L[ℂ] E)) (x : E)
    (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun s => f (ρ s x)))
    (μ : Measure S) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    ((∃ s : S, ρ s x = 0) ↔ ∀ p : ℝ, 0 < p → ∀ f : StrongDual ℂ E,
        (∫ s, ‖f (ρ s x)‖ ^ p ∂μ) = 0) ∧
      ((∃ s : S, ρ s x = 0) ↔ ∃ p : ℝ, 0 < p ∧ ∀ f : StrongDual ℂ E,
        (∫ s, ‖f (ρ s x)‖ ^ p ∂μ) = 0) := by
  obtain ⟨ν, hνprobability, _, hνsupport, hμ⟩ :=
    exists_fullSupportProbability_groupIdeal i hi hinjective hleft habsorb μ
  have hmoments (p : ℝ) (hp : 0 < p) (f : StrongDual ℂ E) :
      (∫ s, ‖f (ρ s x)‖ ^ p ∂μ) = ∫ g, ‖f (ρ (i g) x)‖ ^ p ∂ν := by
    have hf : Continuous (fun s => ‖f (ρ s x)‖ ^ p) :=
      (hcontinuous f).norm.rpow_const (fun _ => Or.inr hp.le)
    rw [hμ, integral_map hi.measurable.aemeasurable hf.aestronglyMeasurable]
  have hcriterion (p : ℝ) (hp : 0 < p) :
      (∀ f : StrongDual ℂ E, (∫ s, ‖f (ρ s x)‖ ^ p ∂μ) = 0) ↔ ∃ s : S, ρ s x = 0 := by
    simp_rw [hmoments p hp]
    exact (fullSupportCoefficientMoments_eq_zero_iff i ρ x (fun f =>
      (hcontinuous f).comp hi) ν hp).trans
        (exists_annihilator_iff_group_identity i ρ habsorb x).symm
  refine ⟨⟨fun hx p hp => (hcriterion p hp).2 hx, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    exact (hcriterion 1 zero_lt_one).1 (h 1 zero_lt_one)
  · intro hx
    exact ⟨1, zero_lt_one, (hcriterion 1 zero_lt_one).2 hx⟩
  · rintro ⟨p, hp, hf⟩
    exact (hcriterion p hp).1 hf

end Coefficients

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.StableMeans -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# Invariant means on the compact semigroup

The real positive functional of a mean is represented by its regular probability measure.
Translation invariance then identifies the measure with Haar measure on the group ideal.
This proves the compact-host form of Lemma 4.1 of Barthmann, Farhangi and Kuznetsova,
arXiv:2509.24003v3.
-/

section

open MeasureTheory Set
open scoped CompactlySupported

namespace Mixing.JdLGBridge

section Mean

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S]

/-- A continuous real function on a compact space has compact support. -/
def compactRealFunction (f : S → ℝ) (hf : Continuous f) : C_c(S, ℝ) :=
  ⟨⟨f, hf⟩, HasCompactSupport.of_compactSpace _⟩

/-- The real positive functional of a normalized left-invariant mean on a compact semigroup.
We use compactly supported continuous functions, which on this space include all continuous
functions. -/
structure LeftInvariantContinuousMean (hleft : ∀ s : S, Continuous (fun t => s * t)) where
  functional : C_c(S, ℝ) →ₚ[ℝ] ℝ
  normalized : functional (compactRealFunction (fun _ => 1) continuous_const) = 1
  translate : ∀ (s : S) (f : C_c(S, ℝ)),
    functional (compactRealFunction (fun t => f (s * t)) (f.continuous.comp (hleft s))) =
      functional f

namespace LeftInvariantContinuousMean

variable [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {hleft : ∀ s : S, Continuous (fun t => s * t)} (m : LeftInvariantContinuousMean hleft)

instance rieszMeasure_probability : IsProbabilityMeasure (RealRMK.rieszMeasure m.functional) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := (RealRMK.integral_rieszMeasure m.functional
    (compactRealFunction (fun _ : S => 1) continuous_const)).trans m.normalized
  change (∫ _ : S, (1 : ℝ) ∂RealRMK.rieszMeasure m.functional) = 1 at h
  simpa only [integral_const, smul_eq_mul, mul_one] using h

instance rieszMeasure_leftInvariant :
    Measure.IsMulLeftInvariant (RealRMK.rieszMeasure m.functional) := by
  constructor
  intro s
  let μ := RealRMK.rieszMeasure m.functional
  let translation : S → S := fun t => s * t
  have htranslation : Continuous translation := hleft s
  have : IsFiniteMeasure (μ.map translation) := μ.isFiniteMeasure_map translation
  have : (μ.map translation).InnerRegular := Measure.InnerRegular.map_of_continuous htranslation
  change μ.map translation = μ
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : AEStronglyMeasurable (fun t => f t) (μ.map translation) :=
    f.continuous.aestronglyMeasurable
  rw [integral_map htranslation.measurable.aemeasurable hf]
  have h := RealRMK.integral_rieszMeasure m.functional
    (compactRealFunction (fun t => f (s * t)) (f.continuous.comp (hleft s)))
  exact h.trans ((m.translate s f).trans (RealRMK.integral_rieszMeasure m.functional f).symm)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The left-invariant mean integrates the restriction of each continuous function against
normalized Haar measure on the compact group ideal. -/
theorem apply_eq_groupIdealHaar (i : G →ₙ* S) (hi : Continuous i)
    (hinjective : Function.Injective i) (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (f : C_c(S, ℝ)) :
    m.functional f = ∫ g, f (i g) ∂normalizedHaar G := by
  have hμ := leftInvariantProbability_eq_groupIdealHaar i hi hinjective hleft habsorb
    (RealRMK.rieszMeasure m.functional)
  have hf : AEStronglyMeasurable (fun t => f t) ((normalizedHaar G).map i) :=
    f.continuous.aestronglyMeasurable
  rw [← RealRMK.integral_rieszMeasure, hμ, integral_map hi.measurable.aemeasurable hf]

end LeftInvariantContinuousMean

end Mean

section Stability

variable {S G E : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S]
  [T2Space S] [MeasurableSpace S] [BorelSpace S]
  [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The functional in the compact-host version of (9) applied to a matrix coefficient. -/
noncomputable def compactCoefficientMoment
    {hleft : ∀ s : S, Continuous (fun t => s * t)} (m : LeftInvariantContinuousMean hleft)
    (ρ : S →ₙ* (E →L[ℂ] E)) (x : E) (f : StrongDual ℂ E)
    (hcontinuous : Continuous (fun s => f (ρ s x))) (p : ℝ) (hp : 0 < p) : ℝ :=
  m.functional <| compactRealFunction (fun s => ‖f (ρ s x)‖ ^ p)
    (hcontinuous.norm.rpow_const (fun _ => Or.inr hp.le))

/-- Almost weak stability is equivalent to vanishing of all coefficient moments at any
positive power, and to vanishing at some common positive power. The mean here is the mean
on the compact semigroup, as represented in (11) of the paper. -/
theorem almostWeaklyStable_iff_continuousMeanMoments
    {hleft : ∀ s : S, Continuous (fun t => s * t)} (m : LeftInvariantContinuousMean hleft)
    (i : G →ₙ* S) (hi : Continuous i) (hinjective : Function.Injective i)
    (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (ρ : S →ₙ* (E →L[ℂ] E)) (x : E)
    (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun s => f (ρ s x))) :
    ((∃ s : S, ρ s x = 0) ↔ ∀ (p : ℝ) (hp : 0 < p) (f : StrongDual ℂ E),
        compactCoefficientMoment m ρ x f (hcontinuous f) p hp = 0) ∧
      ((∃ s : S, ρ s x = 0) ↔ ∃ (p : ℝ) (hp : 0 < p), ∀ f : StrongDual ℂ E,
        compactCoefficientMoment m ρ x f (hcontinuous f) p hp = 0) := by
  have hmoment (p : ℝ) (hp : 0 < p) (f : StrongDual ℂ E) :
      compactCoefficientMoment m ρ x f (hcontinuous f) p hp =
        ∫ s, ‖f (ρ s x)‖ ^ p ∂RealRMK.rieszMeasure m.functional :=
    (RealRMK.integral_rieszMeasure m.functional _).symm
  have hcriterion := almostWeaklyStable_iff_invariantProbabilityMoments i hi hinjective
    hleft habsorb ρ x hcontinuous (RealRMK.rieszMeasure m.functional)
  refine ⟨⟨fun hx p hp f => (hmoment p hp f).trans (hcriterion.1.mp hx p hp f), ?_⟩,
    ⟨?_, ?_⟩⟩
  · intro h
    exact hcriterion.1.mpr fun p hp f => (hmoment p hp f).symm.trans (h p hp f)
  · intro hx
    obtain ⟨p, hp, hf⟩ := hcriterion.2.mp hx
    exact ⟨p, hp, fun f => (hmoment p hp f).trans (hf f)⟩
  · rintro ⟨p, hp, hf⟩
    exact hcriterion.2.mpr ⟨p, hp, fun f => (hmoment p hp f).symm.trans (hf f)⟩

end Stability

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.StableReturns -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# Weak return sets of full invariant measure

The weak-neighborhood criterion of Theorem 4.2 on the compact semigroup host,
for an invariant Borel probability measure.
-/

section

open MeasureTheory Set

namespace Mixing.JdLGBridge

/-- A continuous function on a space with a full-support probability measure is constantly
`y` when the preimage of each open neighborhood of `y` has full measure. -/
theorem continuous_eq_const_of_measure_preimage_eq_one {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {f : X → Y} {y : Y} (hf : Continuous f)
    (hfull : ∀ U : Set Y, IsOpen U → y ∈ U → μ (f ⁻¹' U) = 1) :
    ∀ x : X, f x = y := by
  intro x
  by_contra hxy
  obtain ⟨U, V, hU, hV, hyU, hxV, hUV⟩ := t2_separation (Ne.symm hxy)
  have hnull : μ (f ⁻¹' U)ᶜ = 0 := by
    rw [measure_compl (hU.preimage hf).measurableSet (measure_ne_top μ _),
      measure_univ, hfull U hU hyU, tsub_self]
  have hsubset : f ⁻¹' V ⊆ (f ⁻¹' U)ᶜ := fun _ hV' hU' =>
    Set.disjoint_left.mp hUV hU' hV'
  exact ((hV.preimage hf).measure_ne_zero μ ⟨x, hxV⟩) (measure_mono_null hsubset hnull)

variable {S G E : Type*} [Semigroup S] [TopologicalSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] [Group G] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The compact-host form of the weak-neighborhood return criterion in Theorem 4.2(iii).
Almost weak stability is equivalent to assigning measure one to every weak return set. -/
theorem almostWeaklyStable_iff_weakReturnFullMeasure
    (i : G →ₙ* S) (hi : Continuous i) (hinjective : Function.Injective i)
    (hleft : ∀ s : S, Continuous (fun t => s * t)) (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (ρ : S →ₙ* (E →L[ℂ] E)) (x : E)
    (hcontinuous : Continuous (fun s => toWeakSpace ℂ E (ρ s x)))
    (μ : Measure S) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    (∃ s : S, ρ s x = 0) ↔ ∀ U : Set (WeakSpace ℂ E), IsOpen U → 0 ∈ U →
      μ ((fun s => toWeakSpace ℂ E (ρ s x)) ⁻¹' U) = 1 := by
  let φ : G → WeakSpace ℂ E := fun g => toWeakSpace ℂ E (ρ (i g) x)
  have hφ : Continuous φ := hcontinuous.comp hi
  obtain ⟨ν, hνprobability, _, hνsupport, hμ⟩ :=
    exists_fullSupportProbability_groupIdeal i hi hinjective hleft habsorb μ
  have hreturn (U : Set (WeakSpace ℂ E)) (hU : IsOpen U) :
      μ ((fun s => toWeakSpace ℂ E (ρ s x)) ⁻¹' U) = ν (φ ⁻¹' U) := by
    rw [hμ, Measure.map_apply hi.measurable (hU.preimage hcontinuous).measurableSet]
    rfl
  have hidentity := exists_annihilator_iff_group_identity i ρ habsorb x
  constructor
  · intro hx U hU hUzero
    have hpoint (g : G) : ρ (i g) x = 0 := by
      calc
        ρ (i g) x = ρ (i (g * 1)) x := by rw [mul_one]
        _ = ρ (i g) (ρ (i 1) x) := by simp only [map_mul]; rfl
        _ = 0 := by rw [hidentity.mp hx, map_zero]
    have hpreimage : φ ⁻¹' U = univ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      simpa only [φ, hpoint, map_zero] using hUzero
    rw [hreturn U hU, hpreimage, measure_univ]
  · intro h
    have hpoint := continuous_eq_const_of_measure_preimage_eq_one hφ
      (fun U hU hUzero => (hreturn U hU).symm.trans (h U hU hUzero)) (1 : G)
    apply hidentity.mpr
    apply (toWeakSpace ℂ E).injective
    simpa only [φ, map_zero] using hpoint

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.StableOperator -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# The Haar and mean criteria on the weak operator closure

For the operator closure itself, the abstract annihilator condition is exactly
membership of zero in the weak closure of the original vector orbit.
-/

section

open MeasureTheory Set

namespace Mixing.JdLGBridge

variable {S E : Type*} [Semigroup S] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (π : S →ₙ* (E →L[ℂ] E))

/-- Left translations of the weak operator closure are continuous. -/
theorem continuous_leftTranslate_weakOperatorClosure (s : weakOperatorClosure π) :
    Continuous (fun t : weakOperatorClosure π => s * t) :=
  continuous_const_mul s

/-- The orbit map of the weak operator closure is continuous into the weak space. -/
theorem continuous_weakOrbit_closureAction (x : E) :
    Continuous (fun s : weakOperatorClosure π => toWeakSpace ℂ E (closureAction π s x)) :=
  WeakBilin.continuous_of_continuous_eval _ fun f =>
    (ContinuousLinearMapWOT.continuous_dual_apply x f).comp continuous_subtype_val

/-- A scalar coefficient of the action of the weak operator closure is continuous. -/
theorem continuous_closureAction_coefficient (x : E) (f : StrongDual ℂ E) :
    Continuous (fun s : weakOperatorClosure π => f (closureAction π s x)) :=
  (ContinuousLinearMapWOT.continuous_dual_apply x f).comp continuous_subtype_val

variable [CompactSpace (weakOperatorClosure π)] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)]

/-- The compact-host mean version of Lemma 4.1 for an actual operator representation.
The mean acts on the continuous functions of the weak operator closure. -/
theorem weakOrbitClosure_iff_compactMeanMoments
    (K : GroupIdeal (weakOperatorClosure π)) [CompactSpace K.carrier]
    [MeasurableSpace K.carrier] [BorelSpace K.carrier]
    (m : LeftInvariantContinuousMean (continuous_leftTranslate_weakOperatorClosure π)) (x : E) :
    ((0 : WeakSpace ℂ E) ∈ closure (range fun s : S => toWeakSpace ℂ E (π s x)) ↔
      ∀ (p : ℝ) (hp : 0 < p) (f : StrongDual ℂ E),
        compactCoefficientMoment m (closureAction π) x f
          (continuous_closureAction_coefficient π x f) p hp = 0) ∧
    ((0 : WeakSpace ℂ E) ∈ closure (range fun s : S => toWeakSpace ℂ E (π s x)) ↔
      ∃ (p : ℝ) (hp : 0 < p), ∀ f : StrongDual ℂ E,
        compactCoefficientMoment m (closureAction π) x f
          (continuous_closureAction_coefficient π x f) p hp = 0) := by
  let i : K.carrier →ₙ* weakOperatorClosure π := ⟨Subtype.val, fun _ _ => rfl⟩
  have habsorb (s : weakOperatorClosure π) : ∃ g : K.carrier, i g = i 1 * s :=
    ⟨⟨K.identity * s, K.mul_mem_right K.identity_mem s⟩, rfl⟩
  have hmean := almostWeaklyStable_iff_continuousMeanMoments m i continuous_subtype_val
    Subtype.val_injective habsorb (closureAction π) x (continuous_closureAction_coefficient π x)
  have hstable := stable_iff_zero_mem_weakOrbitClosure (π := π)
    (isCompact_iff_compactSpace.mpr inferInstance) x
  exact ⟨hstable.symm.trans hmean.1, hstable.symm.trans hmean.2⟩

/-- The compact-host weak-return form of Theorem 4.2(iii) for the actual operator
representation and an invariant Borel probability on the weak operator closure. -/
theorem weakOrbitClosure_iff_compactWeakReturnFullMeasure
    (K : GroupIdeal (weakOperatorClosure π)) [CompactSpace K.carrier]
    [MeasurableSpace K.carrier] [BorelSpace K.carrier] (x : E)
    (μ : Measure (weakOperatorClosure π)) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] :
    (0 : WeakSpace ℂ E) ∈ closure (range fun s : S => toWeakSpace ℂ E (π s x)) ↔
      ∀ U : Set (WeakSpace ℂ E), IsOpen U → 0 ∈ U →
        μ ((fun s => toWeakSpace ℂ E (closureAction π s x)) ⁻¹' U) = 1 := by
  let i : K.carrier →ₙ* weakOperatorClosure π := ⟨Subtype.val, fun _ _ => rfl⟩
  have habsorb (s : weakOperatorClosure π) : ∃ g : K.carrier, i g = i 1 * s :=
    ⟨⟨K.identity * s, K.mul_mem_right K.identity_mem s⟩, rfl⟩
  have hret := almostWeaklyStable_iff_weakReturnFullMeasure i continuous_subtype_val
    Subtype.val_injective (continuous_leftTranslate_weakOperatorClosure π) habsorb
    (closureAction π) x (continuous_weakOrbit_closureAction π x) μ
  have hstable := stable_iff_zero_mem_weakOrbitClosure (π := π)
    (isCompact_iff_compactSpace.mpr inferInstance) x
  exact hstable.symm.trans hret

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.StableBiMean -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# The group ideal of a bi-invariant mean

A bi-invariant mean on a compact semitopological semigroup gives a compact group ideal.
The ideal is the support of the regular probability measure representing the mean.
-/

section

open MeasureTheory Set
open scoped CompactlySupported

namespace Mixing.JdLGBridge

/-- For a continuous map from a compact Hausdorff space, pushing forward a regular measure
takes its support to the image of its support. -/
theorem support_map_eq_image_of_compact {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X) [μ.Regular]
    {f : X → Y} (hf : Continuous f) : (μ.map f).support = f '' μ.support := by
  have hclosed : IsClosed (f '' μ.support) :=
    ((Measure.isClosed_support (μ := μ)).isCompact.image hf).isClosed
  apply le_antisymm
  · apply Measure.support_subset_of_isClosed hclosed
    change (μ.map f) (f '' μ.support)ᶜ = 0
    rw [Measure.map_apply hf.measurable hclosed.isOpen_compl.measurableSet]
    apply measure_mono_null _ (Measure.measure_compl_support_of_regular (μ := μ))
    exact fun x hx hxSupport => hx ⟨x, hxSupport, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Measure.support_eq_forall_isOpen] at hx ⊢
    intro U hxU hU
    rw [Measure.map_apply hf.measurable hU.measurableSet]
    exact hx _ hxU (hU.preimage hf)

section Ideal

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S]

/-- The support of a regular two-sided invariant probability is a compact group ideal. -/
theorem exists_groupIdeal_of_biInvariantProbability
    (hleft : ∀ s : S, Continuous (s * ·)) (hright : ∀ s : S, Continuous (· * s))
    (μ : Measure S) [IsProbabilityMeasure μ] [μ.Regular]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] :
    ∃ K : GroupIdeal S, K.carrier = μ.support := by
  have hL (s : S) : (s * ·) '' μ.support = μ.support := by
    rw [← support_map_eq_image_of_compact μ (hleft s),
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]
  have hR (s : S) : (· * s) '' μ.support = μ.support := by
    rw [← support_map_eq_image_of_compact μ (hright s),
      Measure.IsMulRightInvariant.map_mul_right_eq_self]
  have hn : μ.support.Nonempty := by
    by_contra h
    have hEmpty := Set.not_nonempty_iff_eq_empty.mp h
    have hnull := Measure.measure_compl_support_of_regular (μ := μ)
    simp [hEmpty] at hnull
  have hclosed : IsCompact μ.support := (Measure.isClosed_support (μ := μ)).isCompact
  have hleftMem (s : S) {a : S} (ha : a ∈ μ.support) : s * a ∈ μ.support :=
    hL s ▸ ⟨a, ha, rfl⟩
  have hrightMem {a : S} (ha : a ∈ μ.support) (s : S) : a * s ∈ μ.support :=
    hR s ▸ ⟨a, ha, rfl⟩
  obtain ⟨e, he, hee⟩ := exists_idempotent_in_compact_subsemigroup hright μ.support hn hclosed
    (fun a _ _ hb => hleftMem a hb)
  have hleftId {a : S} (ha : a ∈ μ.support) : e * a = a := by
    obtain ⟨b, _, rfl⟩ := show a ∈ (e * ·) '' μ.support from (hL e).symm ▸ ha
    rw [← mul_assoc, hee]
  have hrightId {a : S} (ha : a ∈ μ.support) : a * e = a := by
    obtain ⟨b, _, rfl⟩ := show a ∈ (· * e) '' μ.support from (hR e).symm ▸ ha
    rw [mul_assoc, hee]
  refine ⟨⟨μ.support, e, he, hleftMem, @hrightMem, @hleftId, @hrightId, ?_⟩, rfl⟩
  intro a ha
  obtain ⟨b, hb, hab⟩ := show e ∈ (a * ·) '' μ.support from (hL a).symm ▸ he
  obtain ⟨c, hc, hca⟩ := show e ∈ (· * a) '' μ.support from (hR a).symm ▸ he
  change a * b = e at hab
  change c * a = e at hca
  have hcb : c = b := calc
    c = c * e := (hrightId hc).symm
    _ = c * (a * b) := by rw [hab]
    _ = (c * a) * b := (mul_assoc _ _ _).symm
    _ = e * b := by rw [hca]
    _ = b := hleftId hb
  exact ⟨b, hb, hcb ▸ hca, hab⟩

namespace LeftInvariantContinuousMean

variable {hleft : ∀ s : S, Continuous (s * ·)} (m : LeftInvariantContinuousMean hleft)

/-- Right invariance for a left-invariant positive functional. -/
def IsRightInvariant (hright : ∀ s : S, Continuous (· * s)) : Prop :=
  ∀ (s : S) (f : C_c(S, ℝ)),
    m.functional (compactRealFunction (fun t => f (t * s)) (f.continuous.comp (hright s))) =
      m.functional f

/-- Right invariance of the mean gives right invariance of the representing measure. -/
theorem rieszMeasure_rightInvariant {hright : ∀ s : S, Continuous (· * s)}
    (hm : m.IsRightInvariant hright) : Measure.IsMulRightInvariant
      (RealRMK.rieszMeasure m.functional) := by
  constructor
  intro s
  let μ := RealRMK.rieszMeasure m.functional
  let translation : S → S := fun t => t * s
  have htranslation : Continuous translation := hright s
  have : IsFiniteMeasure (μ.map translation) := μ.isFiniteMeasure_map translation
  have : (μ.map translation).InnerRegular := Measure.InnerRegular.map_of_continuous htranslation
  change μ.map translation = μ
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : AEStronglyMeasurable (fun t => f t) (μ.map translation) :=
    f.continuous.aestronglyMeasurable
  rw [integral_map htranslation.measurable.aemeasurable hf]
  have h := RealRMK.integral_rieszMeasure m.functional
    (compactRealFunction (fun t => f (t * s)) (f.continuous.comp (hright s)))
  exact h.trans ((hm s f).trans (RealRMK.integral_rieszMeasure m.functional f).symm)

/-- The forward implication in the minimal-idempotent criterion of Theorem 1.1,
from a bi-invariant mean on continuous functions to a compact group ideal. -/
theorem exists_compact_groupIdeal_of_biInvariant {hright : ∀ s : S, Continuous (· * s)}
    (hm : m.IsRightInvariant hright) : ∃ K : GroupIdeal S, IsCompact K.carrier := by
  have := m.rieszMeasure_rightInvariant hm
  obtain ⟨K, hK⟩ := exists_groupIdeal_of_biInvariantProbability hleft hright
    (RealRMK.rieszMeasure m.functional)
  exact ⟨K, hK ▸ (Measure.isClosed_support.isCompact :
    IsCompact (RealRMK.rieszMeasure m.functional).support)⟩

/-- A normalized bi-invariant mean gives a unique minimal idempotent. -/
theorem existsUnique_minimalIdempotent_of_biInvariant {hright : ∀ s : S, Continuous (· * s)}
    (hm : m.IsRightInvariant hright) : ∃! e : S, IsMinimalIdempotent e :=
  (exists_compact_groupIdeal_iff_existsUnique_minimalIdempotent hright).mp
    (m.exists_compact_groupIdeal_of_biInvariant hm)

end LeftInvariantContinuousMean

/-- Lemma 4.1 on a compact semitopological host with a bi-invariant mean. The compact
group ideal is obtained from the mean, supplying all the assumptions of the criterion. -/
theorem almostWeaklyStable_iff_biInvariantMeanMoments
    {hleft : ∀ s : S, Continuous (s * ·)} {hright : ∀ s : S, Continuous (· * s)}
    (m : LeftInvariantContinuousMean hleft) (hm : m.IsRightInvariant hright)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : S →ₙ* (E →L[ℂ] E)) (x : E)
    (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun s => f (ρ s x))) :
    ((∃ s : S, ρ s x = 0) ↔ ∀ (p : ℝ) (hp : 0 < p) (f : StrongDual ℂ E),
        compactCoefficientMoment m ρ x f (hcontinuous f) p hp = 0) ∧
      ((∃ s : S, ρ s x = 0) ↔ ∃ (p : ℝ) (hp : 0 < p), ∀ f : StrongDual ℂ E,
        compactCoefficientMoment m ρ x f (hcontinuous f) p hp = 0) := by
  obtain ⟨K, hK⟩ := m.exists_compact_groupIdeal_of_biInvariant hm
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K.carrier := borel K.carrier
  let : BorelSpace K.carrier := ⟨rfl⟩
  let i : K.carrier →ₙ* S := ⟨Subtype.val, fun _ _ => rfl⟩
  have habsorb (s : S) : ∃ g : K.carrier, i g = i 1 * s :=
    ⟨⟨K.identity * s, K.mul_mem_right K.identity_mem s⟩, rfl⟩
  exact almostWeaklyStable_iff_continuousMeanMoments m i continuous_subtype_val
    Subtype.val_injective habsorb ρ x hcontinuous

end Ideal

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.MeasuredTransfer -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# Transfer of measured means to the compact operator closure

Pull a continuous test back to the measured semigroup and apply the
given mean on L∞. The Riesz measure of the resulting functional permits
the invariance identity to extend from represented elements to their
closure. This is the bridge in Lemma 4.1 and Theorem 4.2.
-/

section

open MeasureTheory Set
open scoped CompactlySupported ENNReal Topology

namespace Mixing.JdLGBridge.MeasuredMean

variable {S : Type*} [MeasurableSpace S] {measure : Measure S}

/-- Right invariance on essentially bounded measurable representatives. -/
def IsRightInvariant [Mul S] (m : MeasuredMean measure) : Prop :=
  ∀ (s : S) (f : S → ℝ) (hf : MemLp f ∞ measure) (ht : MemLp (f ∘ (· * s)) ∞ measure),
    m.value (f ∘ (· * s)) ht = m.value f hf

section Transfer

variable {T : Type*} [Semigroup S] [Semigroup T] [TopologicalSpace T] [CompactSpace T]
  [T2Space T] [MeasurableSpace T] [BorelSpace T]
  (m : MeasuredMean measure) (i : S →ₙ* T) (hi : Measurable i)
  (hleft : ∀ t : T, Continuous (t * ·)) (hright : ∀ t : T, Continuous (· * t))

include hi

omit [T2Space T] in
theorem memLp_comp (f : C_c(T, ℝ)) : MemLp (f ∘ i) ∞ measure :=
  memLp_top_of_bound (f.continuous.measurable.comp hi).aestronglyMeasurable
    ‖f.toContinuousMap‖ (ae_of_all _ fun s ↦ f.toContinuousMap.norm_coe_le_norm (i s))

/-- Restrict a measured mean to pullbacks of continuous functions. -/
noncomputable def continuousFunctional : C_c(T, ℝ) →ₚ[ℝ] ℝ where
  toFun f := m.value (f ∘ i) (memLp_comp i hi f)
  map_add' f g := (m.value_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans
    (m.value_add (memLp_comp i hi f) (memLp_comp i hi g))
  map_smul' c f := (m.value_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans
    (m.value_smul c (memLp_comp i hi f))
  monotone' _ _ h := m.value_mono (ae_of_all _ fun s ↦ h (i s))

omit [T2Space T] in
theorem continuousFunctional_one :
    m.continuousFunctional i hi (compactRealFunction (fun _ ↦ 1) continuous_const) = 1 :=
  (m.value_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans m.value_one

omit [Semigroup S] [Semigroup T] hi in
/-- Invariance of a normalized positive functional extends from a dense set
of translations to the whole compact semitopological host. -/
theorem continuousFunctional_translate_of_dense {X : Type*} (j : X → T)
    (Φ : C_c(T, ℝ) →ₚ[ℝ] ℝ)
    (hunit : Φ (compactRealFunction (fun _ ↦ 1) continuous_const) = 1)
    (L : T → T → T) (hL₁ : ∀ t, Continuous fun s ↦ L s t)
    (hL₂ : ∀ s, Continuous (L s)) (hd : DenseRange j)
    (hinv : ∀ s : X, ∀ f : C_c(T, ℝ),
      Φ (compactRealFunction (f ∘ L (j s)) (f.continuous.comp (hL₂ (j s)))) = Φ f)
    (t : T) (f : C_c(T, ℝ)) :
    Φ (compactRealFunction (f ∘ L t) (f.continuous.comp (hL₂ t))) = Φ f := by
  let μ := RealRMK.rieszMeasure Φ
  have hμ : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff_real.mpr
    have h := (RealRMK.integral_rieszMeasure Φ
      (compactRealFunction (fun _ : T ↦ 1) continuous_const)).trans
        hunit
    change (∫ _ : T, (1 : ℝ) ∂μ) = 1 at h
    simpa only [integral_const, smul_eq_mul, mul_one] using h
  have hcont : Continuous fun s ↦ ∫ z, f (L s z) ∂μ :=
    continuous_integral_of_separatelyContinuous μ (fun s z ↦ f (L s z))
      (fun z ↦ f.continuous.comp (hL₁ z)) (fun s ↦ f.continuous.comp (hL₂ s))
      ‖f.toContinuousMap‖ (fun s z ↦ f.toContinuousMap.norm_coe_le_norm (L s z))
  have hr (s : T) : (∫ z, f (L s z) ∂μ) =
      Φ (compactRealFunction (f ∘ L s) (f.continuous.comp (hL₂ s))) :=
    RealRMK.integral_rieszMeasure Φ
      (compactRealFunction (f ∘ L s) (f.continuous.comp (hL₂ s)))
  have he := hd.equalizer hcont (continuous_const (y := Φ f))
    (funext fun s ↦ (hr (j s)).trans (hinv s f))
  exact (hr t).symm.trans (congrFun he t)

/-- A left-invariant mean transfers to the compact host of a dense measurable
representation. Measurability is the only regularity required of the map. -/
noncomputable def toContinuousMean (hd : DenseRange i) (hm : m.IsLeftInvariant) :
    LeftInvariantContinuousMean hleft where
  functional := m.continuousFunctional i hi
  normalized := m.continuousFunctional_one i hi
  translate t f := by
    apply continuousFunctional_translate_of_dense i (m.continuousFunctional i hi)
      (m.continuousFunctional_one i hi) (· * ·) hright hleft hd _ t f
    intro s g
    have hEq (a : S) : g (i s * i a) = g (i (s * a)) := by rw [map_mul i]
    have htr : MemLp ((g ∘ i) ∘ (s * ·)) ∞ measure := (memLp_comp i hi
      (compactRealFunction (g ∘ (i s * ·)) (g.continuous.comp (hleft (i s))))).ae_eq
        (ae_of_all _ hEq)
    exact (m.value_congr_ae (ae_of_all _ hEq)).trans (hm s _ (memLp_comp i hi g) htr)

theorem toContinuousMean_rightInvariant (hd : DenseRange i) (hm : m.IsLeftInvariant)
    (hmr : m.IsRightInvariant) :
    (m.toContinuousMean i hi hleft hright hd hm).IsRightInvariant hright := by
  intro t f
  apply continuousFunctional_translate_of_dense i (m.continuousFunctional i hi)
    (m.continuousFunctional_one i hi) (fun s z ↦ z * s) hleft hright hd _ t f
  intro s g
  have hEq (a : S) : g (i a * i s) = g (i (a * s)) := by rw [map_mul i]
  have htr : MemLp ((g ∘ i) ∘ (· * s)) ∞ measure := (memLp_comp i hi
    (compactRealFunction (g ∘ (· * i s)) (g.continuous.comp (hright (i s))))).ae_eq
      (ae_of_all _ hEq)
  exact (m.value_congr_ae (ae_of_all _ hEq)).trans (hmr s _ (memLp_comp i hi g) htr)

end Transfer

open Filter

/-- Lower left Banach density of a measurable set, defined using all
left-invariant means on the given measure space. -/
noncomputable def lowerBanachDensity [Semigroup S] (A : Set S) (hA : MeasurableSet A) : ℝ :=
  sInf {r : ℝ | ∃ m : MeasuredMean measure, m.IsLeftInvariant ∧ m.mass A hA = r}

theorem lowerBanachDensity_eq_one_iff [Semigroup S] (m : MeasuredMean measure)
    (hm : m.IsLeftInvariant) (A : Set S) (hA : MeasurableSet A) :
    lowerBanachDensity (measure := measure) A hA = 1 ↔
      ∀ m : MeasuredMean measure, m.IsLeftInvariant → m.mass A hA = 1 := by
  unfold lowerBanachDensity
  constructor
  · intro h n hn
    have hbounded : BddBelow {r : ℝ | ∃ m : MeasuredMean measure, m.IsLeftInvariant ∧
        m.mass A hA = r} := ⟨0, fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.mass_nonneg hA⟩
    exact le_antisymm (n.mass_le_one hA)
      (h ▸ csInf_le hbounded ⟨n, hn, rfl⟩)
  · intro h
    have heq : {r : ℝ | ∃ m : MeasuredMean measure, m.IsLeftInvariant ∧ m.mass A hA = r} = {1} := by
      ext r
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact mem_singleton_iff.2 (h q hq)
      · rintro hr
        exact ⟨m, hm, (h m hm).trans (mem_singleton_iff.1 hr).symm⟩
    rw [heq, csInf_singleton]

end Mixing.JdLGBridge.MeasuredMean
end

/-! ## Mixing.SupportingJdLG.AverageLimits -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# Limits of Følner test averages

Bounded continuous tests have limits along each ultrafilter refining the
averaging filter. These limits define a positive normalized functional.
Asymptotic left invariance makes it left invariant on the dense image,
and its restriction to the compact group ideal is normalized Haar.
-/

section

open Filter MeasureTheory Set
open scoped CompactlySupported Topology

namespace Mixing.JdLGBridge

section Limit

variable {T I : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
  [MeasurableSpace T] [BorelSpace T]
  (ν : I → Measure T) (hprob : ∀ n, IsProbabilityMeasure (ν n))

/-- The normalized average of a continuous test at one stage. -/
noncomputable def continuousTestIntegral (n : I) (f : C_c(T, ℝ)) : ℝ :=
  ∫ t, f t ∂ν n

include hprob

omit [T2Space T] [BorelSpace T] in
private theorem exists_ultrafilter_test_limit (u : Ultrafilter I) (f : C_c(T, ℝ)) :
    ∃ a : ℝ, Tendsto (fun n ↦ continuousTestIntegral ν n f) u (𝓝 a) := by
  let g := fun n ↦ continuousTestIntegral ν n f
  have hb (n : I) : ‖g n‖ ≤ ‖f.toContinuousMap‖ := by
    let : IsProbabilityMeasure (ν n) := hprob n
    have h := norm_integral_le_of_norm_le_const (μ := ν n) (f := fun t ↦ f t)
      (ae_of_all _ fun t ↦ f.toContinuousMap.norm_coe_le_norm t)
    simpa only [g, continuousTestIntegral, probReal_univ, mul_one] using h
  have hmem : Metric.closedBall (0 : ℝ) ‖f.toContinuousMap‖ ∈ u.map g := by
    change g ⁻¹' Metric.closedBall 0 ‖f.toContinuousMap‖ ∈ u
    have hset : g ⁻¹' Metric.closedBall 0 ‖f.toContinuousMap‖ = univ := by
      ext n
      simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
      exact hb n
    rw [hset]
    exact univ_mem
  obtain ⟨a, _, ha⟩ :=
    (isCompact_closedBall (0 : ℝ) ‖f.toContinuousMap‖).ultrafilter_le_nhds' (u.map g) hmem
  exact ⟨a, ha⟩

variable {S : Type*} [Semigroup S] [Semigroup T] [SeparatelyContinuousMul T]

/-- Convergence of the average of each continuous test on a compact host
with a group ideal, from the left translation condition on the dense
represented semigroup. This test condition follows from total variation
Følner convergence of the probabilities. -/
theorem tendsto_testIntegral_of_left_asymptoticInvariant
    (l : Filter I) (i : S →ₙ* T) (hi : DenseRange i)
    (K : GroupIdeal T) [CompactSpace K.carrier] [IsTopologicalGroup K.carrier]
    [MeasurableSpace K.carrier] [BorelSpace K.carrier]
    (hFolner : ∀ (s : S) (f : C_c(T, ℝ)),
      Tendsto (fun n ↦ continuousTestIntegral ν n
        (compactRealFunction (f ∘ (i s * ·)) (f.continuous.comp (continuous_const_mul (i s)))) -
        continuousTestIntegral ν n f) l (𝓝 0))
    (f : C_c(T, ℝ)) :
    Tendsto (fun n ↦ continuousTestIntegral ν n f) l
      (𝓝 (∫ g : K.carrier, f g ∂normalizedHaar K.carrier)) := by
  apply (tendsto_iff_ultrafilter _ _ _).2
  intro u hu
  let a := fun g ↦ (exists_ultrafilter_test_limit ν hprob u g).choose
  have ha (g : C_c(T, ℝ)) :
      Tendsto (fun n ↦ continuousTestIntegral ν n g) u (𝓝 (a g)) :=
    (exists_ultrafilter_test_limit ν hprob u g).choose_spec
  have hint (g : C_c(T, ℝ)) (n : I) : Integrable (fun t ↦ g t) (ν n) :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  let Φ : C_c(T, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := a
      map_add' := fun g h ↦ by
        apply tendsto_nhds_unique (ha (g + h))
        have he (n : I) : continuousTestIntegral ν n (g + h) =
            continuousTestIntegral ν n g + continuousTestIntegral ν n h :=
          integral_add (hint g n) (hint h n)
        simpa only [he] using (ha g).add (ha h)
      map_smul' := fun r g ↦ by
        change a (r • g) = r * a g
        apply tendsto_nhds_unique (ha (r • g))
        have he (n : I) : continuousTestIntegral ν n (r • g) =
            r * continuousTestIntegral ν n g :=
          integral_smul r (fun t ↦ g t)
        simpa only [he] using (ha g).const_mul r
      monotone' := fun g h hgh ↦
        le_of_tendsto_of_tendsto' (ha g) (ha h) fun n ↦
          integral_mono (hint g n) (hint h n) fun t ↦ hgh t }
  have hunit : Φ (compactRealFunction (fun _ ↦ 1) continuous_const) = 1 := by
    apply tendsto_nhds_unique (ha _)
    have he (n : I) : continuousTestIntegral ν n
        (compactRealFunction (fun _ ↦ 1) continuous_const) = 1 := by
      let : IsProbabilityMeasure (ν n) := hprob n
      unfold continuousTestIntegral
      exact integral_eq_const (ae_of_all _ fun _ ↦ rfl)
    simpa only [he] using (tendsto_const_nhds (x := (1 : ℝ)) (f := (u : Filter I)))
  have hL (t : T) : Continuous (t * ·) := continuous_const_mul t
  have hInv (s : S) (g : C_c(T, ℝ)) :
      Φ (compactRealFunction (g ∘ (i s * ·)) (g.continuous.comp (hL (i s)))) = Φ g := by
    let gs := compactRealFunction (g ∘ (i s * ·)) (g.continuous.comp (hL (i s)))
    have hv := tendsto_nhds_unique ((ha gs).sub (ha g)) ((hFolner s g).mono_left hu)
    exact sub_eq_zero.mp hv
  let m : LeftInvariantContinuousMean hL := ⟨Φ, hunit,
    MeasuredMean.continuousFunctional_translate_of_dense i Φ hunit (· * ·)
      (fun t ↦ continuous_mul_const t) hL hi hInv⟩
  let j : K.carrier →ₙ* T := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  have habsorb (t : T) : ∃ g : K.carrier, j g = j 1 * t :=
    ⟨⟨K.identity * t, K.mul_mem_right K.identity_mem t⟩, rfl⟩
  have hvalue := m.apply_eq_groupIdealHaar j continuous_subtype_val Subtype.val_injective habsorb f
  exact hvalue ▸ ha f

end Limit

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.MeasuredCriteria -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/




/-!
# Stability criteria on measured semigroups

The compact-host moment characterization pulls back to the given measured
semigroup, where an arbitrary left-invariant L∞ mean and lower left Banach
density give equivalent criteria.
-/

section

open MeasureTheory Set
open scoped CompactlySupported ENNReal Topology

namespace Mixing.JdLGBridge

variable {S E : Type*} [Semigroup S] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (π : S →ₙ* (E →L[ℂ] E))
  [CompactSpace (weakOperatorClosure π)] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)]
  (hπ : Measurable (closureInclusion π))

/-- The upper bound of a coefficient on the compact operator closure. -/
noncomputable def coefficientBound (x : E) (f : StrongDual ℂ E) : ℝ :=
  ‖(⟨(fun s ↦ f (closureAction π s x)), continuous_closureAction_coefficient π x f⟩ :
    C(weakOperatorClosure π, ℂ))‖

omit [MeasurableSpace S] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)] in
theorem norm_coefficient_le_coefficientBound (x : E) (f : StrongDual ℂ E) (s : S) :
    ‖f (π s x)‖ ≤ coefficientBound π x f := by
  let g : C(weakOperatorClosure π, ℂ) :=
    ⟨(fun t ↦ f (closureAction π t x)), continuous_closureAction_coefficient π x f⟩
  exact g.norm_coe_le_norm (closureInclusion π s)

include hπ

omit [CompactSpace (weakOperatorClosure π)] in
theorem measurable_coefficient (x : E) (f : StrongDual ℂ E) :
    Measurable fun s : S ↦ f (π s x) :=
  (continuous_closureAction_coefficient π x f).measurable.comp hπ

omit [CompactSpace (weakOperatorClosure π)] in
theorem measurableSet_weakReturn (x : E) {U : Set (WeakSpace ℂ E)} (hU : IsOpen U) :
    MeasurableSet ((fun s : S ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U) :=
  (hU.preimage (continuous_weakOrbit_closureAction π x)).measurableSet.preimage hπ

/-- Bi-amenability of the measured semigroup supplies admissibility for a
relatively weakly compact, measurably represented semigroup. This is the
measured-semigroup case of Corollary 1.4. -/
theorem admissible_of_measuredBiInvariantMean (b : MeasuredMean μ)
    (hbL : b.IsLeftInvariant) (hbR : b.IsRightInvariant) : IsJdLGAdmissible π := by
  let m := b.toContinuousMean (closureInclusion π) hπ
    (fun t ↦ continuous_const_mul t) (fun t ↦ continuous_mul_const t)
    (denseRange_closureInclusion π) hbL
  have hR : m.IsRightInvariant (fun t ↦ continuous_mul_const t) :=
    b.toContinuousMean_rightInvariant (closureInclusion π) hπ
      (fun t ↦ continuous_const_mul t) (fun t ↦ continuous_mul_const t)
      (denseRange_closureInclusion π) hbL hbR
  exact ⟨isCompact_iff_compactSpace.mpr inferInstance,
    m.existsUnique_minimalIdempotent_of_biInvariant hR⟩

/-- The coefficient moment in part (ii) of Theorem 4.2. -/
noncomputable def measuredCoefficientMoment (m : MeasuredMean μ)
    (x : E) (f : StrongDual ℂ E) (p : ℝ) (hp : 0 < p) : ℝ :=
  m.value (fun s ↦ ‖f (π s x)‖ ^ p)
    (MeasuredMean.memLp_norm_rpow (measurable_coefficient π hπ x f) hp
      (norm_coefficient_le_coefficientBound π x f))

/-- The equivalence between almost weak stability and all coefficient
moments in Theorem 4.2(i)–(ii), valid for any single positive exponent. -/
theorem stable_iff_measuredCoefficientMoments (hadm : IsJdLGAdmissible π) (m : MeasuredMean μ)
    (hm : m.IsLeftInvariant) (x : E) (p : ℝ) (hp : 0 < p) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ f : StrongDual ℂ E, measuredCoefficientMoment π hπ m x f p hp = 0 := by
  obtain ⟨K, hK⟩ := exists_groupIdeal_of_admissible hadm
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K.carrier := borel K.carrier
  let : BorelSpace K.carrier := ⟨rfl⟩
  let mT := m.toContinuousMean (closureInclusion π) hπ
    (continuous_leftTranslate_weakOperatorClosure π) (fun t ↦ continuous_mul_const t)
    (denseRange_closureInclusion π) hm
  have h := (weakOrbitClosure_iff_compactMeanMoments π K mT x).2
  rw [stable_iff_zero_mem_weakOrbitClosure hadm.1]
  refine ⟨fun hx f ↦ ?_, fun hs ↦ h.mpr ⟨p, hp, ?_⟩⟩
  · have hh := ((weakOrbitClosure_iff_compactMeanMoments π K mT x).1.mp hx) p hp f
    exact hh
  · intro f
    exact hs f

/-- Theorem 4.2(i)–(iii) stated through weakly open returns of full mean. -/
theorem stable_iff_measuredWeakReturns (hadm : IsJdLGAdmissible π) (m : MeasuredMean μ)
    (hm : m.IsLeftInvariant) (x : E) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ U : Set (WeakSpace ℂ E), ∀ hU : IsOpen U, 0 ∈ U →
        m.mass ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)
          (measurableSet_weakReturn π hπ x hU) = 1 := by
  refine (stable_iff_measuredCoefficientMoments π hπ hadm m hm x 1 zero_lt_one).trans ?_
  exact (m.weakReturns_iff_coefficientMoments (fun s ↦ π s x)
    (fun _ hU ↦ measurableSet_weakReturn π hπ x hU) (measurable_coefficient π hπ x)
    (coefficientBound π x) (norm_coefficient_le_coefficientBound π x) 1 zero_lt_one).symm

/-- Theorem 4.2(i)–(iv) with literal lower left Banach density, the infimum
over the masses assigned by all left-invariant means. -/
theorem stable_iff_lowerBanachDensityWeakReturns (b : MeasuredMean μ)
    (hbL : b.IsLeftInvariant) (hbR : b.IsRightInvariant) (x : E) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ U : Set (WeakSpace ℂ E), ∀ hU : IsOpen U, 0 ∈ U →
        MeasuredMean.lowerBanachDensity (measure := μ)
          ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)
          (measurableSet_weakReturn π hπ x hU) = 1 := by
  have hadm := admissible_of_measuredBiInvariantMean π hπ b hbL hbR
  constructor
  · intro hx U hU h0
    refine (MeasuredMean.lowerBanachDensity_eq_one_iff b hbL _ _).2 fun m hm ↦ ?_
    exact (stable_iff_measuredWeakReturns π hπ hadm m hm x).1 hx U hU h0
  · intro hh
    refine (stable_iff_measuredWeakReturns π hπ hadm b hbL x).2 fun U hU h0 ↦ ?_
    exact (MeasuredMean.lowerBanachDensity_eq_one_iff b hbL _ _).1 (hh U hU h0) b hbL

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.Orbits -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# Norm-precompact orbits and reversibility

Under the norm-separation hypothesis of Theorem 3.1, a norm-precompact
orbit belongs to the reversible part. The argument applies the separation
hypothesis to the almost weakly stable component of the vector.
-/

section

namespace Mixing.JdLGBridge

open Set

variable {S 𝕜 E : Type*} [Semigroup S] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The orbit has a compact closure in the norm topology. -/
def HasPrecompactOrbit (π : S →ₙ* (E →L[𝕜] E)) (x : E) : Prop :=
  IsCompact (closure (Set.range fun s ↦ π s x))

private theorem weakOperatorClosure_apply_mem_normOrbitClosure
    (π : S →ₙ* (E →L[𝕜] E)) (x : E) (hx : HasPrecompactOrbit π x)
    (A : weakOperatorClosure π) : A.1 x ∈ closure (Set.range fun s ↦ π s x) := by
  let C := closure (Set.range fun s ↦ π s x)
  let weak := toWeakSpaceCLM 𝕜 E
  have hclosed : IsClosed (weak '' C) := (hx.image weak.continuous).isClosed
  let evaluate : (E →WOT[𝕜] E) → WeakSpace 𝕜 E := fun T ↦ weak (T x)
  have heval : Continuous evaluate :=
    WeakBilin.continuous_of_continuous_eval _ fun f ↦
      ContinuousLinearMapWOT.continuous_dual_apply x f
  have hsub : ((weakRepresentation π).srange : Set (E →WOT[𝕜] E)) ⊆
      evaluate ⁻¹' (weak '' C) := by
    rintro _ ⟨s, rfl⟩
    exact ⟨π s x, subset_closure ⟨s, rfl⟩, rfl⟩
  have hA := closure_minimal hsub (hclosed.preimage heval) A.2
  obtain ⟨y, hy, heq⟩ := hA
  exact ((toWeakSpace 𝕜 E).injective heq) ▸ hy

/-- The precompact-orbit-to-reversible implication in Theorem 3.1. The uniform
positive lower bound for each nonzero precompact orbit excludes any nonzero
almost weakly stable component. -/
theorem reversible_of_precompactOrbit_of_separated
    {π : S →ₙ* (E →L[𝕜] E)} (hπ : IsJdLGAdmissible π)
    (hseparated : ∀ y : E, y ≠ 0 → HasPrecompactOrbit π y →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s : S, δ ≤ ‖π s y‖)
    (x : E) (hx : HasPrecompactOrbit π x) : IsReversible (closureAction π) x := by
  obtain ⟨K, _⟩ := exists_groupIdeal_of_admissible hπ
  let P := K.projection (closureAction π)
  let y := x - P x
  have hyzero : P y = 0 := by
    change P (x - P x) = 0
    rw [map_sub, K.projection_apply_apply (closureAction π) x, sub_self]
  let changeVector : E → E := fun z ↦ z - P z
  have hcont : Continuous changeVector := continuous_id.sub P.continuous
  have hcomm (s : S) : P (π s x) = π s (P x) := by
    let A : weakOperatorClosure π := ⟨weakRepresentation π s, subset_closure ⟨s, rfl⟩⟩
    exact K.projection_commutes (closureAction π) A x
  have hsub : Set.range (fun s ↦ π s y) ⊆
      changeVector '' closure (Set.range (fun s ↦ π s x)) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨π s x, subset_closure ⟨s, rfl⟩, ?_⟩
    change π s x - P (π s x) = π s (x - P x)
    rw [hcomm, map_sub]
  have hC := hx.image hcont
  have hy : HasPrecompactOrbit π y :=
    hC.of_isClosed_subset isClosed_closure (closure_minimal hsub hC.isClosed)
  have hzero : (0 : E) ∈ closure (Set.range fun s ↦ π s y) := by
    have hp := weakOperatorClosure_apply_mem_normOrbitClosure π y hy K.identity
    change P y ∈ closure (Set.range fun s ↦ π s y) at hp
    simpa only [hyzero] using hp
  apply (K.reversible_iff_fixed (closureAction π) x).2
  by_contra hfix
  have hne : y ≠ 0 := fun hy ↦ hfix ((sub_eq_zero.mp hy).symm)
  obtain ⟨δ, hδ, hlower⟩ := hseparated y hne hy
  have hclosed : IsClosed {z : E | δ ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hsubset : Set.range (fun s : S ↦ π s y) ⊆ {z : E | δ ≤ ‖z‖} := by
    rintro _ ⟨s, rfl⟩
    exact hlower s
  have hδzero : δ ≤ ‖(0 : E)‖ := closure_minimal hsubset hclosed hzero
  exact hδ.not_ge (by simpa using hδzero)

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.ReversibleOrbits -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/









/-! # Compact norms of reversible orbits

A countable monoid generates a compact subgroup in a compact semitopological
group. An orbit of that subgroup is norm-separable by Hahn–Banach separation.
Baire category on the compact subgroup then upgrades weak orbit continuity
to norm continuity. The sequential criterion for compactness applies this
argument to an arbitrary sequence of points in the original orbit.
-/

section

open Filter Set Topology

namespace Mixing.JdLGBridge

section Bounds

variable {X 𝕜 E : Type*} [TopologicalSpace X] [CompactSpace X] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A weakly operator-continuous family indexed by a compact space is uniformly
bounded in operator norm on a Banach space. -/
theorem exists_operatorBound_of_compact_wot [CompleteSpace E] (A : X → E →L[𝕜] E)
    (hA : Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (A a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a, ‖A a‖ ≤ C := by
  have hpoint (x : E) : ∃ C, ∀ a, ‖A a x‖ ≤ C := by
    obtain ⟨C, hC⟩ := banach_steinhaus
      (g := fun a ↦ NormedSpace.inclusionInDoubleDual 𝕜 E (A a x)) fun f ↦ by
        have hcont : Continuous fun a ↦ ‖f (A a x)‖ :=
          ((ContinuousLinearMapWOT.continuous_dual_apply x f).comp hA).norm
        obtain ⟨B, hB⟩ := (isCompact_range hcont).bddAbove
        exact ⟨B, fun a ↦ hB (mem_range_self a)⟩
    refine ⟨C, fun a ↦ ?_⟩
    rw [← (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map (A a x)]
    exact hC a
  obtain ⟨C, hC⟩ := banach_steinhaus hpoint
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun a ↦ (hC a).trans (le_max_left _ _)⟩

end Bounds

section CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SeparatelyContinuousMul G]

private theorem exists_subgroup_topologicalClosure (M : Submonoid G) :
    ∃ H : Subgroup G, (H : Set G) = (M.topologicalClosure : Set G) := by
  let N := M.topologicalClosure
  have hInv {a : G} (ha : a ∈ N) : a⁻¹ ∈ N := by
    let A := (a * ·) '' (N : Set G)
    have hcompact : IsCompact A := M.isClosed_topologicalClosure.isCompact.image
      (continuous_const_mul a)
    have hnonempty : A.Nonempty := ⟨a * 1, 1, N.one_mem, rfl⟩
    have hmul : ∀ p ∈ A, ∀ q ∈ A, p * q ∈ A := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨p * (a * q), N.mul_mem hp (N.mul_mem ha hq), (mul_assoc a p (a * q)).symm⟩
    obtain ⟨e, he, hee⟩ := exists_idempotent_in_compact_subsemigroup continuous_mul_const
      A hnonempty hcompact hmul
    have he1 : e = 1 := mul_left_cancel (hee.trans (mul_one e).symm)
    obtain ⟨y, hy, hay⟩ := he
    change a * y = e at hay
    have hy1 : y = a⁻¹ := by calc
      y = a⁻¹ * (a * y) := by simp
      _ = a⁻¹ := by rw [hay, he1, mul_one]
    exact hy1 ▸ hy
  exact ⟨{ N with inv_mem' := hInv }, rfl⟩

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem isClosed_image_convex_toWeakSpace {C : Set E} [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [LocallyConvexSpace ℝ E] (hC : IsClosed C) (hcC : Convex ℝ C) :
    IsClosed (toWeakSpace 𝕜 E '' C) := by
  rw [← hC.closure_eq, hcC.toWeakSpace_closure 𝕜]
  exact isClosed_closure

variable (A : G →ₙ* (E →L[𝕜] E))

omit [CompactSpace G] [T2Space G] [SeparatelyContinuousMul G] in
private theorem continuous_weak_eval
    (hA : Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (A a)) (x : E) :
    Continuous fun a ↦ toWeakSpace 𝕜 E (A a x) :=
  WeakBilin.continuous_of_continuous_eval _ fun f ↦
    (ContinuousLinearMapWOT.continuous_dual_apply x f).comp hA

private theorem continuous_orbit_of_separable
    (hA : Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (A a)) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ a, ‖A a‖ ≤ C) (x : E)
    (hs : TopologicalSpace.IsSeparable (range fun a ↦ A a x)) :
    Continuous fun a ↦ A a x := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have hweak := continuous_weak_eval A hA x
  obtain ⟨D, hcD, hD⟩ := hs
  let : Countable D := hcD.to_subtype
  apply continuous_iff_continuousAt.2
  intro b
  apply Metric.tendsto_nhds.2
  intro ε hε
  let r := ε / (4 * C)
  have hr : 0 < r := div_pos hε (mul_pos (by norm_num) hC)
  let F (v : D) : Set G := {a | A a x ∈ Metric.closedBall (v : E) r}
  have hclosed (v : D) : IsClosed (F v) := by
    have hweakClosed := isClosed_image_convex_toWeakSpace (𝕜 := 𝕜)
      (Metric.isClosed_closedBall (x := (v : E)) (ε := r)) (convex_closedBall _ _)
    convert hweakClosed.preimage hweak using 1
    ext a
    simp only [F, mem_ofPred_eq, mem_preimage, mem_image]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩,
      fun ⟨y, hy, heq⟩ ↦ (toWeakSpace 𝕜 E).injective heq ▸ hy⟩
  have hcover : (⋃ v, F v) = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨v, hv, hva⟩ := Metric.mem_closure_iff.1 (hD (mem_range_self a)) r hr
    exact mem_iUnion.2 ⟨⟨v, hv⟩, hva.le⟩
  obtain ⟨v, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hba : (a * b⁻¹) * b = a := by simp [mul_assoc]
  have hev : ∀ᶠ g in 𝓝 b, (a * b⁻¹) * g ∈ F v := by
    apply (continuous_const_mul (a * b⁻¹)).continuousAt (x := b)
    change F v ∈ 𝓝 ((a * b⁻¹) * b)
    rw [hba]
    exact mem_interior_iff_mem_nhds.1 ha
  have hau : a ∈ F v := interior_subset ha
  have hav : A a x ∈ Metric.closedBall (v : E) r := hau
  filter_upwards [hev] with g hg
  have hd : dist (A ((a * b⁻¹) * g) x) (A a x) ≤ r + r :=
    (dist_triangle_right _ _ _).trans (add_le_add hg hav)
  have hfirst : A (b * a⁻¹) (A ((a * b⁻¹) * g) x) = A g x := by
    change (A (b * a⁻¹) * A ((a * b⁻¹) * g)) x = _
    rw [← map_mul]
    simp [mul_assoc]
  have hsecond : A (b * a⁻¹) (A a x) = A b x := by
    change (A (b * a⁻¹) * A a) x = _
    rw [← map_mul]
    simp [mul_assoc]
  calc
    dist (A g x) (A b x) =
        ‖A (b * a⁻¹) (A ((a * b⁻¹) * g) x - A a x)‖ := by
      rw [map_sub, hfirst, hsecond, dist_eq_norm]
    _ ≤ C * dist (A ((a * b⁻¹) * g) x) (A a x) := by
      rw [dist_eq_norm]
      exact (A (b * a⁻¹)).le_of_opNorm_le (hbound _) _
    _ ≤ C * (r + r) := mul_le_mul_of_nonneg_left hd hC.le
    _ < ε := by
      have hEq : C * (r + r) = ε / 2 := by
        dsimp only [r]
        field_simp
        ring
      rw [hEq]
      linarith

private theorem countable_submonoid_of_countable {M : Type*} [Monoid M] {s : Set M}
    (hs : s.Countable) : (Submonoid.closure s : Set M).Countable := by
  let : Countable s := hs.to_subtype
  let : Countable (FreeMonoid s) := FreeMonoid.toList.injective.countable
  rw [Submonoid.closure_eq_mrange]
  exact countable_range _

/-- A weakly continuous action of a compact semitopological group by bounded
operators on a Banach space has norm-compact orbits. The representation need
only be multiplicative. Its identity operator may be a projection. -/
theorem isCompact_normOrbit_of_wot [CompleteSpace E]
    (hA : Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (A a)) (x : E) :
    IsCompact (range fun a ↦ A a x) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  obtain ⟨C, hC, hbound⟩ := exists_operatorBound_of_compact_wot (fun a ↦ A a) hA
  apply IsSeqCompact.isCompact
  intro u hu
  choose g hg using hu
  let M : Submonoid G := Submonoid.closure (range g)
  obtain ⟨H, hH⟩ := exists_subgroup_topologicalClosure M
  have hMc : (M : Set G).Countable := countable_submonoid_of_countable (countable_range g)
  let D := (fun a : G ↦ A a x) '' (M : Set G)
  let V : Set E := Submodule.span ℝ D
  have hV : Convex ℝ V := (Submodule.span ℝ D).convex
  have hWeakClosed := isClosed_image_convex_toWeakSpace (𝕜 := 𝕜) isClosed_closure hV.closure
  have hWeakSub : (M : Set G) ⊆
      (fun a : G ↦ toWeakSpace 𝕜 E (A a x)) ⁻¹' (toWeakSpace 𝕜 E '' closure V) :=
    fun a ha ↦ ⟨A a x, subset_closure (Submodule.subset_span ⟨a, ha, rfl⟩), rfl⟩
  have hHclosed : IsClosed (H : Set G) := hH ▸ isClosed_closure
  let : CompactSpace H := isCompact_iff_compactSpace.1 hHclosed.isCompact
  let : SeparatelyContinuousMul H := IsInducing.separatelyContinuousMul H.subtype (by
    rw [H.coe_subtype]
    exact IsInducing.subtypeVal)
  have hclosure := closure_minimal hWeakSub (hWeakClosed.preimage (continuous_weak_eval A hA x))
  have hOrbitSub : range (fun a : H ↦ A a.1 x) ⊆ closure V := by
    rintro _ ⟨a, rfl⟩
    have ha : a.1 ∈ closure (M : Set G) := by
      change a.1 ∈ (M.topologicalClosure : Set G)
      rw [← hH]
      exact a.2
    obtain ⟨z, hz, he⟩ := hclosure ha
    change A a.1 x ∈ closure V
    rwa [← (toWeakSpace 𝕜 E).injective he]
  have hsep : TopologicalSpace.IsSeparable (range fun a : H ↦ A a.1 x) :=
    ((hMc.image _).isSeparable.span.closure).mono hOrbitSub
  have hcont := continuous_orbit_of_separable (A.comp H.subtype.toMulHom)
    (hA.comp continuous_subtype_val) hC (fun a ↦ hbound a) x hsep
  have hseq := (isCompact_range hcont).isSeqCompact
  have huH (n : ℕ) : u n ∈ range (fun a : H ↦ A a.1 x) := by
    have hn : g n ∈ H := by
      change g n ∈ (H : Set G)
      rw [hH]
      exact M.le_topologicalClosure (Submonoid.subset_closure (mem_range_self n))
    exact ⟨⟨g n, hn⟩, hg n⟩
  obtain ⟨y, ⟨a, rfl⟩, φ, hφ, huφ⟩ := hseq huH
  exact ⟨A a.1 x, mem_range_self a.1, φ, hφ, huφ⟩

end CompactGroup

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.ReversibleAction -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-! # Reversible orbits and the group ideal of a weak operator closure -/

section

open Filter Set Topology

namespace Mixing.JdLGBridge

section GroupIdeal

variable {S 𝕜 E : Type*} [Semigroup S] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {π : S →ₙ* (E →L[𝕜] E)} (K : GroupIdeal (weakOperatorClosure π))

/-- The group ideal acts by its ambient norm-continuous linear operators. -/
noncomputable def GroupIdeal.operatorAction : K.carrier →ₙ* (E →L[𝕜] E) :=
  (closureAction π).comp ⟨Subtype.val, fun _ _ ↦ rfl⟩

theorem GroupIdeal.continuous_wot_operatorAction :
    Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (K.operatorAction a) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem GroupIdeal.isCompact_normOrbit [CompleteSpace E] (hK : IsCompact K.carrier)
    (x : E) : IsCompact (Set.range fun a ↦ K.operatorAction a x) := by
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.1 hK
  let : SeparatelyContinuousMul K.carrier := IsInducing.separatelyContinuousMul
    (⟨Subtype.val, fun _ _ ↦ rfl⟩ : K.carrier →ₙ* weakOperatorClosure π)
    (IsInducing.subtypeVal (t := K.carrier))
  exact isCompact_normOrbit_of_wot K.operatorAction K.continuous_wot_operatorAction x

/-- Every reversible vector has norm-precompact orbit. This proves the
forward implication in Theorem 3.1 without a separability hypothesis. -/
theorem precompactOrbit_of_reversible [CompleteSpace E] (hπ : IsJdLGAdmissible π) (x : E)
    (hx : IsReversible (closureAction π) x) : HasPrecompactOrbit π x := by
  obtain ⟨K, hK⟩ := exists_groupIdeal_of_admissible hπ
  have hx' := (K.reversible_iff_fixed (closureAction π) x).1 hx
  have hsub : range (fun s ↦ π s x) ⊆ range (fun a ↦ K.operatorAction a x) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨K.groupRetraction (closureInclusion π s), ?_⟩
    change closureAction π (K.identity * closureInclusion π s) x = π s x
    rw [K.identity_mul_eq_mul_identity, map_mul]
    change closureAction π (closureInclusion π s) (K.projection (closureAction π) x) = π s x
    rw [hx']
    rfl
  have hcompact := K.isCompact_normOrbit hK x
  exact hcompact.of_isClosed_subset isClosed_closure (closure_minimal hsub hcompact.isClosed)

/-- The norm-precompact-orbit characterization under the separation hypothesis of
Theorem 3.1. -/
theorem reversible_iff_precompactOrbit_of_separated [CompleteSpace E]
    (hπ : IsJdLGAdmissible π)
    (hseparated : ∀ y : E, y ≠ 0 → HasPrecompactOrbit π y →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s : S, δ ≤ ‖π s y‖) (x : E) :
    IsReversible (closureAction π) x ↔ HasPrecompactOrbit π x :=
  ⟨precompactOrbit_of_reversible hπ x, reversible_of_precompactOrbit_of_separated hπ hseparated x⟩

end GroupIdeal

section Representations

variable {G 𝕜 E : Type*} [Group G] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- Corollary 3.2. A unital group representation satisfies the norm-separation
hypothesis, since each operator has its represented inverse in the same
uniformly bounded family. -/
theorem group_reversible_iff_precompactOrbit (π : G →* (E →L[𝕜] E))
    (hπ : IsJdLGAdmissible π.toMulHom) (x : E) :
    IsReversible (closureAction π.toMulHom) x ↔ HasPrecompactOrbit π.toMulHom x := by
  apply reversible_iff_precompactOrbit_of_separated hπ
  let : CompactSpace (weakOperatorClosure π.toMulHom) := isCompact_iff_compactSpace.1 hπ.1
  obtain ⟨C, hC, hbound⟩ := exists_operatorBound_of_compact_wot
    (fun a ↦ closureAction π.toMulHom a) continuous_subtype_val
  intro y hy _
  refine ⟨‖y‖ / C, div_pos (norm_pos_iff.2 hy) hC, ?_⟩
  intro g
  apply (div_le_iff₀ hC).2
  have hB : ‖π g⁻¹‖ ≤ C := hbound (closureInclusion π.toMulHom g⁻¹)
  have hnorm : ‖π g⁻¹ (π g y)‖ ≤ C * ‖π g y‖ := (π g⁻¹).le_of_opNorm_le hB _
  have hinv : π g⁻¹ (π g y) = y := by
    change (π g⁻¹ * π g) y = y
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hinv, mul_comm] at hnorm
  exact hnorm

end Representations

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.ReversibleTopology -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/




/-! # Group operations on the compact operator ideal -/

section

open Filter Set Topology

namespace Mixing.JdLGBridge

section Orbits

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SeparatelyContinuousMul G] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- Weak and norm convergence agree on the compact norm orbit. -/
theorem continuous_normOrbit_of_wot (A : G →ₙ* (E →L[𝕜] E))
    (hA : Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (A a)) (x : E) :
    Continuous fun a ↦ A a x := by
  let orbit := range fun a ↦ A a x
  have hO : IsCompact orbit := isCompact_normOrbit_of_wot A hA x
  have hweak : Continuous fun a ↦ toWeakSpace 𝕜 E (A a x) :=
    WeakBilin.continuous_of_continuous_eval _ fun f ↦
      (ContinuousLinearMapWOT.continuous_dual_apply x f).comp hA
  apply continuous_iff_isClosed.2
  intro F hF
  have hc : IsClosed (toWeakSpace 𝕜 E '' (F ∩ orbit)) :=
    ((hO.inter_left hF).image (toWeakSpaceCLM 𝕜 E).continuous).isClosed
  convert hc.preimage hweak using 1
  ext a
  simp only [mem_preimage, mem_image, mem_inter_iff]
  exact ⟨fun h ↦ ⟨A a x, ⟨h, mem_range_self a⟩, rfl⟩,
    fun ⟨y, hy, hya⟩ ↦ (toWeakSpace 𝕜 E).injective hya ▸ hy.1⟩

end Orbits

section Evaluation

variable {X 𝕜 E : Type*} [TopologicalSpace X] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Uniformly bounded operators with continuous pointwise evaluation also
have continuous joint evaluation. -/
theorem continuous_apply_of_operatorBound (A : X → E →L[𝕜] E) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ a, ‖A a‖ ≤ C) (hnorm : ∀ x, Continuous fun a ↦ A a x) :
    Continuous fun p : X × E ↦ A p.1 p.2 := by
  apply continuous_iff_continuousAt.2
  intro p
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hfst : ∀ᶠ q : X × E in 𝓝 p, dist (A q.1 p.2) (A p.1 p.2) < ε / 2 :=
    Metric.tendsto_nhds.1 ((hnorm p.2).comp continuous_fst).continuousAt _ (by positivity)
  have hsnd : ∀ᶠ q : X × E in 𝓝 p, dist q.2 p.2 < ε / (2 * C) :=
    Metric.tendsto_nhds.1 continuous_snd.continuousAt _ (by positivity)
  filter_upwards [hfst, hsnd] with q hq₁ hq₂
  have hdist : dist (A q.1 q.2) (A q.1 p.2) ≤ C * dist q.2 p.2 := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (A q.1).le_of_opNorm_le (hbound q.1) _
  calc
    dist (A q.1 q.2) (A p.1 p.2) ≤
        dist (A q.1 q.2) (A q.1 p.2) + dist (A q.1 p.2) (A p.1 p.2) :=
      dist_triangle _ _ _
    _ ≤ C * dist q.2 p.2 + dist (A q.1 p.2) (A p.1 p.2) := add_le_add_left hdist _
    _ < C * (ε / (2 * C)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hq₂ hC) hq₁
    _ = ε := by field_simp; ring

end Evaluation

section Inverse

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]

/-- Inversion is continuous in a compact Hausdorff group whose multiplication
is jointly continuous. Its graph projects bijectively onto the first factor. -/
theorem continuous_inv_of_compact_mul (hmul : Continuous fun p : G × G ↦ p.1 * p.2) :
    Continuous (fun a : G ↦ a⁻¹) := by
  let graph : Set (G × G) := {p | p.1 * p.2 = 1}
  have hgraph : IsClosed graph := isClosed_eq hmul continuous_const
  let : CompactSpace graph := isCompact_iff_compactSpace.1 hgraph.isCompact
  let e : graph ≃ G :=
    { toFun := fun p ↦ p.1.1
      invFun := fun a ↦ ⟨(a, a⁻¹), mul_inv_cancel a⟩
      left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
        apply Subtype.ext
        have hb : b = a⁻¹ := by
          calc
            b = a⁻¹ * (a * b) := by simp
            _ = a⁻¹ := by rw [show a * b = 1 from h, mul_one]
        exact Prod.ext rfl hb.symm
      right_inv := fun _ ↦ rfl }
  have he : Continuous e := continuous_subtype_val.fst
  exact continuous_subtype_val.snd.comp he.continuous_symm_of_equiv_compact_to_t2

end Inverse

section OperatorGroup

variable {S 𝕜 E : Type*} [Semigroup S] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {π : S →ₙ* (E →L[𝕜] E)} (K : GroupIdeal (weakOperatorClosure π))

theorem GroupIdeal.continuous_norm_eval (hK : IsCompact K.carrier) (x : E) :
    Continuous fun a ↦ K.operatorAction a x := by
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.1 hK
  let : SeparatelyContinuousMul K.carrier := IsInducing.separatelyContinuousMul
    (⟨Subtype.val, fun _ _ ↦ rfl⟩ : K.carrier →ₙ* weakOperatorClosure π)
    (IsInducing.subtypeVal (t := K.carrier))
  exact continuous_normOrbit_of_wot K.operatorAction K.continuous_wot_operatorAction x

/-- The compact group ideal of a weak operator semigroup has jointly continuous
group operations. This follows from norm continuity of its orbit maps. -/
theorem GroupIdeal.isTopologicalGroup_of_isCompact (hK : IsCompact K.carrier) :
    IsTopologicalGroup K.carrier := by
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.1 hK
  obtain ⟨C, hC, hbound⟩ := exists_operatorBound_of_compact_wot
    (fun a ↦ K.operatorAction a) K.continuous_wot_operatorAction
  have hA := K.continuous_norm_eval hK
  have happly := continuous_apply_of_operatorBound (fun a ↦ K.operatorAction a) hC hbound hA
  have hind : IsInducing (fun a : K.carrier ↦ (a.1.1 : E →WOT[𝕜] E)) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hm : Continuous fun p : K.carrier × K.carrier ↦ p.1 * p.2 := by
    apply hind.continuous_iff.2
    apply ContinuousLinearMapWOT.continuous_of_dual_apply_continuous
    intro x f
    have hc : Continuous fun p : K.carrier × K.carrier ↦
        K.operatorAction p.1 (K.operatorAction p.2 x) :=
      happly.comp (continuous_fst.prodMk ((hA x).comp continuous_snd))
    exact f.continuous.comp hc
  exact { continuous_mul := hm, continuous_inv := continuous_inv_of_compact_mul hm }

end OperatorGroup

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.ReversibleHaar -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-! # The invariant mean from the compact group ideal -/

section

open MeasureTheory Set
open scoped CompactlySupported

namespace Mixing.JdLGBridge

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Normalized Haar measure on a compact group is right invariant as well. -/
instance normalizedHaar_rightInvariant : (normalizedHaar G).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    let ν := (normalizedHaar G).map (· * g)
    have : IsProbabilityMeasure ν :=
      show IsProbabilityMeasure ((normalizedHaar G).map (· * g)) from inferInstance
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν (normalizedHaar G)

end Haar

section Mean

variable {U : Type*} [Semigroup U] [TopologicalSpace U] [CompactSpace U]
  {hleft : ∀ s : U, Continuous (s * ·)} {hright : ∀ s : U, Continuous (· * s)}

/-- Normalized Haar integration over a compact topological group ideal gives a
normalized positive functional invariant under every left and right translation. -/
theorem GroupIdeal.exists_biInvariantMean (K : GroupIdeal U) (hK : IsCompact K.carrier)
    (htop : IsTopologicalGroup K.carrier) :
    ∃ m : LeftInvariantContinuousMean hleft, m.IsRightInvariant hright := by
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.mp hK
  let : IsTopologicalGroup K.carrier := htop
  let : MeasurableSpace K.carrier := borel K.carrier
  let : BorelSpace K.carrier := ⟨rfl⟩
  let μ := normalizedHaar K.carrier
  have hintegrable (f : C_c(U, ℝ)) : Integrable (fun a : K.carrier ↦ f a.1) μ :=
    (f.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let integrate : C_c(U, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ a : K.carrier, f a.1 ∂μ
      map_add' := fun f g ↦ integral_add (hintegrable f) (hintegrable g)
      map_smul' := fun r f ↦ integral_smul r (fun a : K.carrier ↦ f a.1)
      monotone' := fun f g h ↦ integral_mono (hintegrable f) (hintegrable g) (fun a ↦ h a.1) }
  have hleftIntegral (s : U) (f : C_c(U, ℝ)) :
      (∫ a : K.carrier, f (s * a.1) ∂μ) = ∫ a : K.carrier, f a.1 ∂μ := by
    let b : K.carrier := ⟨s * K.identity, K.mul_mem_left s K.identity_mem⟩
    have h (a : K.carrier) : s * a.1 = (b * a).1 := by
      change s * a.1 = (s * K.identity) * a.1
      rw [mul_assoc, K.identity_mul a.2]
    simp_rw [h]
    exact integral_mul_left_eq_self (μ := μ) (fun a : K.carrier ↦ f a.1) b
  have hrightIntegral (s : U) (f : C_c(U, ℝ)) :
      (∫ a : K.carrier, f (a.1 * s) ∂μ) = ∫ a : K.carrier, f a.1 ∂μ := by
    let b : K.carrier := ⟨K.identity * s, K.mul_mem_right K.identity_mem s⟩
    have h (a : K.carrier) : a.1 * s = (a * b).1 := by
      change a.1 * s = a.1 * (K.identity * s)
      rw [← mul_assoc, K.mul_identity a.2]
    simp_rw [h]
    exact integral_mul_right_eq_self (μ := μ) (fun a : K.carrier ↦ f a.1) b
  refine ⟨⟨integrate, ?_, hleftIntegral⟩, hrightIntegral⟩
  change (∫ _ : K.carrier, (1 : ℝ) ∂μ) = 1
  simp

end Mean

section OperatorClosure

variable {S 𝕜 E : Type*} [Semigroup S] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (π : S →ₙ* (E →L[𝕜] E))
  [CompactSpace (weakOperatorClosure π)] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)]

/-- Theorem 1.1. A weakly compact operator semigroup has a unique minimal idempotent
if and only if its continuous functions admit a bi-invariant mean. The mean is
represented by its real positive functional. -/
theorem existsUnique_minimalIdempotent_iff_exists_biInvariantMean :
    (∃! e : weakOperatorClosure π, IsMinimalIdempotent e) ↔
    (∃ m : LeftInvariantContinuousMean
        (fun s : weakOperatorClosure π ↦ continuous_const_mul s),
      m.IsRightInvariant (fun s ↦ continuous_mul_const s)) := by
  constructor
  · intro h
    obtain ⟨K, hK⟩ := exists_compact_groupIdeal_of_existsUnique_minimalIdempotent
      continuous_mul_const h
    exact K.exists_biInvariantMean hK (K.isTopologicalGroup_of_isCompact hK)
  · rintro ⟨m, hm⟩
    exact m.existsUnique_minimalIdempotent_of_biInvariant hm

end OperatorClosure

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.FolnerCriteria -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/









/-!
# Stability from left Følner averages

A family of averaging probabilities is left Følner when the normalized
integrals are asymptotically invariant uniformly over measurable tests
bounded by one. This test formulation uses the total-variation norm.
-/

section

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal Topology

namespace Mixing.JdLGBridge

section Averaging

variable {S I : Type*} [Semigroup S] [MeasurableSpace S]

/-- The left Følner total-variation condition for probability averages. -/
def LeftFolnerProbabilities (ν : I → Measure S) (l : Filter I) : Prop :=
  ∀ s : S, ∀ ε > 0, ∀ᶠ n in l, ∀ g : S → ℝ, Measurable g →
    (∀ t, ‖g t‖ ≤ 1) →
    ‖(∫ t, g (s * t) ∂ν n) - ∫ t, g t ∂ν n‖ < ε

/-- Normalized restriction to a Følner block. -/
noncomputable def normalizedRestrictedMeasure (measure : Measure S) (F : Set S) : Measure S :=
  (measure F)⁻¹ • measure.restrict F

omit [Semigroup S] in
theorem normalizedRestrictedMeasure_probability (measure : Measure S) {F : Set S}
    (hF₀ : measure F ≠ 0) (hFtop : measure F ≠ ∞) :
    IsProbabilityMeasure (normalizedRestrictedMeasure measure F) := by
  constructor
  simp only [normalizedRestrictedMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel hF₀ hFtop]

omit [Semigroup S] in
theorem normalizedRestrictedMeasure_compl (measure : Measure S) {F : Set S}
    (hF : MeasurableSet F) : normalizedRestrictedMeasure measure F Fᶜ = 0 := by
  rw [normalizedRestrictedMeasure, Measure.smul_apply, Measure.restrict_apply hF.compl, compl_inter_self,
    measure_empty, smul_zero]

omit [Semigroup S] in
/-- If the measures of the averaging blocks grow without bound, every
fixed measurable set of finite measure has asymptotic mass zero. -/
theorem normalizedRestrictedMeasure_real_tendsto_zero (measure : Measure S) (F : I → Set S)
    {l : Filter I} (hF : Tendsto (fun n ↦ measure (F n)) l (𝓝 ∞))
    {C : Set S} (hCm : MeasurableSet C) (hC : measure C ≠ ∞) :
    Tendsto (fun n ↦ (normalizedRestrictedMeasure measure (F n)).real C) l (𝓝 0) := by
  have hi : Tendsto (fun n ↦ (measure (F n))⁻¹) l (𝓝 0) := by
    simpa only [one_div, ENNReal.inv_top] using
      (ENNReal.Tendsto.const_div (a := 1) hF (Or.inr ENNReal.one_ne_top))
  have hr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hi
  rw [ENNReal.toReal_zero] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_mul] using hr.mul_const (measure.real C))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  exact Eventually.of_forall fun n ↦ by
    rw [Measure.real, normalizedRestrictedMeasure, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, Measure.restrict_apply hCm]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hC (measure_mono inter_subset_left)) ENNReal.toReal_nonneg

variable {T : Type*} [Semigroup T] [TopologicalSpace T] [SeparatelyContinuousMul T]
  [CompactSpace T] [T2Space T] [MeasurableSpace T] [BorelSpace T]
  (i : S →ₙ* T) (hi : Measurable i)
  (ν : I → Measure S) (hprob : ∀ n, IsProbabilityMeasure (ν n))
  {l : Filter I}

omit [T2Space T] in
include hi in
theorem LeftFolnerProbabilities.tendsto_defect (hν : LeftFolnerProbabilities ν l)
    (s : S) (f : C_c(T, ℝ)) :
    Tendsto (fun n ↦ continuousTestIntegral (fun n ↦ (ν n).map i) n
        (compactRealFunction (f ∘ (i s * ·)) (f.continuous.comp (continuous_const_mul (i s)))) -
        continuousTestIntegral (fun n ↦ (ν n).map i) n f) l (𝓝 0) := by
  let C := ‖f.toContinuousMap‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  let g : S → ℝ := fun t ↦ C⁻¹ * f (i t)
  have hgbound (t : S) : ‖g t‖ ≤ 1 := by
    change ‖C⁻¹ * f (i t)‖ ≤ 1
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le), ← div_eq_inv_mul,
      div_le_one hC]
    exact (f.toContinuousMap.norm_coe_le_norm (i t)).trans (le_add_of_nonneg_right zero_le_one)
  have hgm : Measurable g := measurable_const.mul (f.continuous.measurable.comp hi)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hν s (ε / C) (div_pos hε hC)] with n hn
  have hs := hn g hgm hgbound
  let F := compactRealFunction (f ∘ (i s * ·)) (f.continuous.comp (continuous_const_mul (i s)))
  have hpre (j : C_c(T, ℝ)) :
      continuousTestIntegral (fun n ↦ (ν n).map i) n j = ∫ t, j (i t) ∂ν n :=
    integral_map hi.aemeasurable j.continuous.aestronglyMeasurable
  have he :
      (∫ t, g (s * t) ∂ν n) - ∫ t, g t ∂ν n =
        C⁻¹ * (continuousTestIntegral (fun n ↦ (ν n).map i) n F -
          continuousTestIntegral (fun n ↦ (ν n).map i) n f) := by
    simp only [hpre]
    change ((∫ t, C⁻¹ * f (i (s * t)) ∂ν n) - ∫ t, C⁻¹ * f (i t) ∂ν n) =
      C⁻¹ * ((∫ t, f (i s * i t) ∂ν n) - ∫ t, f (i t) ∂ν n)
    simp only [map_mul i, integral_const_mul, mul_sub]
  rw [he, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le), ← div_eq_inv_mul,
    div_lt_div_iff_of_pos_right hC] at hs
  rwa [dist_zero_right]

include hi hprob in
/-- Continuous test averages of a left Følner family converge to normalized
Haar integration on the group ideal of any compact host. -/
theorem LeftFolnerProbabilities.tendsto_integral (hd : DenseRange i)
    (hν : LeftFolnerProbabilities ν l) (K : GroupIdeal T)
    [CompactSpace K.carrier] [IsTopologicalGroup K.carrier]
    [MeasurableSpace K.carrier] [BorelSpace K.carrier] (f : C_c(T, ℝ)) :
    Tendsto (fun n ↦ ∫ t, f (i t) ∂ν n) l
      (𝓝 (∫ g : K.carrier, f g ∂normalizedHaar K.carrier)) := by
  have h := tendsto_testIntegral_of_left_asymptoticInvariant (fun n ↦ (ν n).map i)
    (fun n ↦ by
      let : IsProbabilityMeasure (ν n) := hprob n
      exact (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).2 inferInstance)
    l i hd K (fun s f ↦ hν.tendsto_defect i hi ν s f) f
  have hpre (n : I) :
      continuousTestIntegral (fun n ↦ (ν n).map i) n f = ∫ t, f (i t) ∂ν n :=
    integral_map hi.aemeasurable f.continuous.aestronglyMeasurable
  simpa only [hpre] using h

end Averaging

section Operator

variable {S E I : Type*} [Semigroup S] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (π : S →ₙ* (E →L[ℂ] E))
  [CompactSpace (weakOperatorClosure π)] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)]
  (hπ : Measurable (closureInclusion π))
  (ν : I → Measure S) (hprob : ∀ n, IsProbabilityMeasure (ν n))
  {l : Filter I} [l.NeBot]

include hπ hprob

/-- Theorem 4.2(i) and (v), for normalized probabilities of a left
Følner family. Every fixed positive exponent gives the same criterion. -/
theorem stable_iff_folnerCoefficientMoments (hν : LeftFolnerProbabilities ν l)
    (hadm : IsJdLGAdmissible π) (x : E) (p : ℝ) (hp : 0 < p) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ f : StrongDual ℂ E, Tendsto (fun n ↦ ∫ s, ‖f (π s x)‖ ^ p ∂ν n) l (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_groupIdeal_of_admissible hadm
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K.carrier := borel K.carrier
  let : BorelSpace K.carrier := ⟨rfl⟩
  let : IsTopologicalGroup K.carrier := K.isTopologicalGroup_of_isCompact hK
  obtain ⟨m, _⟩ := K.exists_biInvariantMean hK (K.isTopologicalGroup_of_isCompact hK)
    (hleft := continuous_leftTranslate_weakOperatorClosure π)
    (hright := fun t ↦ continuous_mul_const t)
  let j : K.carrier →ₙ* weakOperatorClosure π := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  have habsorb (t : weakOperatorClosure π) : ∃ g : K.carrier, j g = j 1 * t :=
    ⟨⟨K.identity * t, K.mul_mem_right K.identity_mem t⟩, rfl⟩
  have hlim (f : StrongDual ℂ E) :
      Tendsto (fun n ↦ ∫ s, ‖f (π s x)‖ ^ p ∂ν n) l
        (𝓝 (compactCoefficientMoment m (closureAction π) x f
          (continuous_closureAction_coefficient π x f) p hp)) := by
    let F := compactRealFunction (fun t ↦ ‖f (closureAction π t x)‖ ^ p)
      ((continuous_closureAction_coefficient π x f).norm.rpow_const (fun _ ↦ Or.inr hp.le))
    have h := hν.tendsto_integral (closureInclusion π) hπ ν hprob
      (denseRange_closureInclusion π) K F
    have hEq := m.apply_eq_groupIdealHaar j continuous_subtype_val Subtype.val_injective habsorb F
    change Tendsto (fun n ↦ ∫ s, F (closureInclusion π s) ∂ν n) l (𝓝 (m.functional F))
    rw [hEq]
    exact h
  rw [stable_iff_zero_mem_weakOrbitClosure hadm.1]
  have hc := weakOrbitClosure_iff_compactMeanMoments π K m x
  constructor
  · intro h f
    exact (hc.1.mp h p hp f) ▸ hlim f
  · intro h
    exact hc.2.mpr ⟨p, hp, fun f ↦ tendsto_nhds_unique (hlim f) (h f)⟩

omit [l.NeBot] in
/-- Almost weak stability makes every weak neighborhood return set have
asymptotic mass one along left Følner probabilities. -/
theorem folnerWeakReturns_of_stable (hν : LeftFolnerProbabilities ν l)
    (hadm : IsJdLGAdmissible π) {x : E} (hx : IsAlmostWeaklyStable (closureAction π) x)
    (U : Set (WeakSpace ℂ E)) (hU : IsOpen U) (h0 : 0 ∈ U) :
    Tendsto (fun n ↦ (ν n).real ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)) l (𝓝 1) := by
  obtain ⟨K, hK⟩ := exists_groupIdeal_of_admissible hadm
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K.carrier := borel K.carrier
  let : BorelSpace K.carrier := ⟨rfl⟩
  let : IsTopologicalGroup K.carrier := K.isTopologicalGroup_of_isCompact hK
  let V := (fun t ↦ toWeakSpace ℂ E (closureAction π t x)) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_weakOrbit_closureAction π x)
  have hdisj : _root_.Disjoint K.carrier Vᶜ := by
    apply disjoint_left.2
    intro t ht hnot
    have ht0 : closureAction π t x = 0 := by
      have htK := K.mul_identity ht
      have hx0 := (K.stable_iff_projection_eq_zero (closureAction π) x).mp hx
      change closureAction π K.identity x = 0 at hx0
      rw [← htK, map_mul]
      change closureAction π t (closureAction π K.identity x) = 0
      rw [hx0, map_zero]
    exact hnot (show toWeakSpace ℂ E (closureAction π t x) ∈ U from by
      rw [ht0, map_zero]; exact h0)
  obtain ⟨F, hFzero, hFone, hFIcc⟩ :=
    exists_continuous_zero_one_of_isClosed hK.isClosed hV.isClosed_compl hdisj
  let f := compactRealFunction F F.continuous
  have hlim := hν.tendsto_integral (closureInclusion π) hπ ν hprob
    (denseRange_closureInclusion π) K f
  have hzero : (∫ g : K.carrier, f g ∂normalizedHaar K.carrier) = 0 :=
    integral_eq_const (ae_of_all _ fun g ↦ hFzero g.property)
  rw [hzero] at hlim
  let A := (fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U
  have hA : MeasurableSet A := measurableSet_weakReturn π hπ x hU
  have hbad : Tendsto (fun n ↦ (ν n).real Aᶜ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    exact Eventually.of_forall fun n ↦ by
      let : IsProbabilityMeasure (ν n) := hprob n
      rw [← integral_indicator_one hA.compl]
      apply integral_mono
      · exact (integrable_const (1 : ℝ)).indicator hA.compl
      · exact Integrable.of_bound (F.continuous.measurable.comp hπ).aestronglyMeasurable 1
          (ae_of_all _ fun s ↦ by
            change ‖F (closureInclusion π s)‖ ≤ 1
            rw [Real.norm_of_nonneg (hFIcc (closureInclusion π s)).1]
            exact (hFIcc (closureInclusion π s)).2)
      · intro s
        by_cases hs : s ∈ Aᶜ
        · rw [indicator_of_mem hs]
          exact (hFone (show closureInclusion π s ∈ Vᶜ from hs)).symm.le
        · rw [indicator_of_notMem hs]
          exact (hFIcc (closureInclusion π s)).1
  have hm (n : I) : (ν n).real A = 1 - (ν n).real Aᶜ := by
    let : IsProbabilityMeasure (ν n) := hprob n
    rw [probReal_compl_eq_one_sub hA, sub_sub_cancel]
  have h1 : Tendsto (fun _ : I ↦ (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have hdiff := h1.sub hbad
  simp only [sub_zero] at hdiff
  exact hdiff.congr' (Eventually.of_forall fun n ↦ (hm n).symm)

/-- Theorem 4.2(i) and (vi), using full probability on each weak return
set. The converse uses the complement of the closed weak orbit. -/
theorem stable_iff_folnerWeakReturns (hν : LeftFolnerProbabilities ν l)
    (hadm : IsJdLGAdmissible π) (x : E) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ U : Set (WeakSpace ℂ E), IsOpen U → 0 ∈ U →
        Tendsto (fun n ↦ (ν n).real ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)) l (𝓝 1) := by
  refine ⟨folnerWeakReturns_of_stable π hπ ν hprob hν hadm, fun h ↦ ?_⟩
  rw [stable_iff_zero_mem_weakOrbitClosure hadm.1]
  by_contra hx
  let U := (closure (range fun s ↦ toWeakSpace ℂ E (π s x)))ᶜ
  have hu : (fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U = ∅ := by
    ext s
    exact ⟨fun hNo ↦ (hNo (subset_closure ⟨s, rfl⟩)).elim, fun hs ↦ hs.elim⟩
  have hlim := h U isClosed_closure.isOpen_compl hx
  rw [hu] at hlim
  have hlim₀ : Tendsto (fun n ↦ (ν n).real (∅ : Set S)) l (𝓝 0) := by
    simp only [measureReal_empty]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hlim₀ hlim)

end Operator

section LowerFolnerDensity

variable {S E A : Type*} {I : A → Type*} [Nonempty A]
  [Semigroup S] [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (π : S →ₙ* (E →L[ℂ] E))
  [CompactSpace (weakOperatorClosure π)] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)]

/-- Theorem 4.2(i) and (vii), with lower density given by the infimum
of the liminf densities along a nonempty family of left Følner nets. The
index type and filter may vary between nets. -/
theorem stable_iff_lowerFolnerDensityWeakReturns (hπ : Measurable (closureInclusion π))
    (hadm : IsJdLGAdmissible π) (x : E) (ν : ∀ a : A, I a → Measure S)
    (l : ∀ a, Filter (I a)) (hl : ∀ a, NeBot (l a))
    (hp : ∀ a n, IsProbabilityMeasure (ν a n))
    (hf : ∀ a, LeftFolnerProbabilities (ν a) (l a)) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ U : Set (WeakSpace ℂ E), IsOpen U → 0 ∈ U →
        sInf (range fun a : A ↦ liminf
          (fun n ↦ (ν a n).real ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)) (l a)) = 1 := by
  constructor
  · intro hx U hU h0
    have ht (a : A) : liminf
        (fun n ↦ (ν a n).real ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)) (l a) = 1 := by
      let : NeBot (l a) := hl a
      exact (folnerWeakReturns_of_stable π hπ (ν a) (hp a) (hf a) hadm hx U hU h0).liminf_eq
    simp only [ht, range_const, csInf_singleton]
  · intro h
    rw [stable_iff_zero_mem_weakOrbitClosure hadm.1]
    by_contra hx
    let U := (closure (range fun s ↦ toWeakSpace ℂ E (π s x)))ᶜ
    have hu : (fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U = ∅ := by
      ext s
      exact ⟨fun hNo ↦ (hNo (subset_closure ⟨s, rfl⟩)).elim, fun hs ↦ hs.elim⟩
    have ht (a : A) : liminf (fun n ↦ (ν a n).real (∅ : Set S)) (l a) = 0 := by
      let : NeBot (l a) := hl a
      simp only [measureReal_empty, liminf_const]
    have hno := h U isClosed_closure.isOpen_compl hx
    simp only [hu, ht, range_const, csInf_singleton] at hno
    exact zero_ne_one hno

end LowerFolnerDensity

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.FolnerMeasuredMeans -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# Invariant means generated by Følner averages

A limit along an ultrafilter extending the averaging filter is a positive
normalized linear functional on real L∞. Nonsingularity allows each
translation test to use a bounded measurable representative. The same
construction realizes the upper and lower density of a fixed measurable
set along the averaging net as values of invariant means.
-/

section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Mixing.JdLGBridge

variable {S I : Type*} [MeasurableSpace S] {μ : Measure S}

private theorem exists_ae_norm_bound {f : S → ℝ} (hf : MemLp f ∞ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ s ∂μ, ‖f s‖ ≤ C := by
  refine ⟨max 1 (eLpNorm f ∞ μ).toReal, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with s hs
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hs
  exact (by simpa using (ENNReal.toReal_mono hf.eLpNorm_ne_top hs).trans (le_max_right ..))

private theorem memLp_top_integrable_of_ac {f : S → ℝ} (hf : MemLp f ∞ μ)
    {ν : Measure S} [IsFiniteMeasure ν] (hac : ν ≪ μ) : Integrable f ν := by
  obtain ⟨C, _, hb⟩ := exists_ae_norm_bound hf
  exact (integrable_const C).mono' (hf.aestronglyMeasurable.mono_ac hac)
    (hb.filter_mono hac.ae_le)

private theorem exists_integral_limit (ν : I → Measure S)
    (hp : ∀ i, IsProbabilityMeasure (ν i)) (hac : ∀ i, ν i ≪ μ)
    (q : Ultrafilter I) {f : S → ℝ} (hf : MemLp f ∞ μ) :
    ∃ a : ℝ, Tendsto (fun i ↦ ∫ s, f s ∂ν i) (q : Filter I) (𝓝 a) := by
  obtain ⟨C, _, hC⟩ := exists_ae_norm_bound hf
  have hb (i : I) : ‖∫ s, f s ∂ν i‖ ≤ C := by
    let : IsProbabilityMeasure (ν i) := hp i
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (hC.filter_mono (hac i).ae_le)
  have hmem : Metric.closedBall (0 : ℝ) C ∈ q.map (fun i ↦ ∫ s, f s ∂ν i) := by
    change ∀ᶠ i in (q : Filter I), (∫ s, f s ∂ν i) ∈ Metric.closedBall 0 C
    exact Eventually.of_forall fun i ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hb i
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℝ) C).ultrafilter_le_nhds' _ hmem
  exact ⟨a, ha⟩

/-- Taking an ultrafilter limit of probability integrals defines a genuine
mean on L∞ of the base measure, provided the probabilities are absolutely
continuous with respect to that measure. -/
theorem exists_measuredMean_of_probability_ultrafilter (ν : I → Measure S)
    (hp : ∀ i, IsProbabilityMeasure (ν i)) (hac : ∀ i, ν i ≪ μ) (q : Ultrafilter I) :
    ∃ m : MeasuredMean μ, ∀ (f : S → ℝ) (hf : MemLp f ∞ μ),
      Tendsto (fun i ↦ ∫ s, f s ∂ν i) (q : Filter I) (𝓝 (m.value f hf)) := by
  let a := fun f : Lp ℝ ∞ μ ↦ (exists_integral_limit ν hp hac q (Lp.memLp f)).choose
  have ha (f : Lp ℝ ∞ μ) : Tendsto (fun i ↦ ∫ s, f s ∂ν i) (q : Filter I) (𝓝 (a f)) :=
    (exists_integral_limit ν hp hac q (Lp.memLp f)).choose_spec
  have hInt (i : I) (f : Lp ℝ ∞ μ) : Integrable (⇑f) (ν i) := by
    let : IsProbabilityMeasure (ν i) := hp i
    exact memLp_top_integrable_of_ac (Lp.memLp f) (hac i)
  let Φ : Lp ℝ ∞ μ →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' f g := by
        apply tendsto_nhds_unique (ha (f + g))
        apply ((ha f).add (ha g)).congr'
        exact Eventually.of_forall fun i ↦ by
          change (∫ s, f s ∂ν i) + (∫ s, g s ∂ν i) = ∫ s, (f + g) s ∂ν i
          rw [integral_congr_ae ((Lp.coeFn_add f g).filter_mono (hac i).ae_le)]
          exact (integral_add (hInt i f) (hInt i g)).symm
      map_smul' c f := by
        change a (c • f) = c * a f
        apply tendsto_nhds_unique (ha (c • f))
        apply ((ha f).const_mul c).congr'
        exact Eventually.of_forall fun i ↦ by
          change c * (∫ s, f s ∂ν i) = ∫ s, (c • f) s ∂ν i
          rw [integral_congr_ae ((Lp.coeFn_smul c f).filter_mono (hac i).ae_le)]
          exact (integral_const_mul c (⇑f)).symm }
  let m : MeasuredMean μ :=
    { functional := Φ
      monotone' f g h := by
        apply le_of_tendsto_of_tendsto' (ha f) (ha g)
        exact fun i ↦ integral_mono_ae (hInt i f) (hInt i g) (h.filter_mono (hac i).ae_le)
      unit' := by
        let z := (memLp_top_constant (μ := μ) 1).toLp (fun _ ↦ 1)
        change a z = 1
        apply tendsto_nhds_unique (ha z)
        apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
        exact Eventually.of_forall fun i ↦ by
          let : IsProbabilityMeasure (ν i) := hp i
          exact (integral_eq_const ((MemLp.coeFn_toLp (memLp_top_constant 1)).filter_mono
            (hac i).ae_le)).symm }
  refine ⟨m, fun f hf ↦ (ha (hf.toLp f)).congr' ?_⟩
  exact Eventually.of_forall fun i ↦ integral_congr_ae (hf.coeFn_toLp.filter_mono (hac i).ae_le)

/-- Nonsingular composition preserves essential boundedness and the
almost-everywhere class of the translated representative. -/
theorem memLp_top_comp_nonsingular {f : S → ℝ} (hf : MemLp f ∞ μ)
    {t : S → S} (ht : QuasiMeasurePreserving t μ μ) : MemLp (f ∘ t) ∞ μ := by
  obtain ⟨C, _, hb⟩ := exists_ae_norm_bound hf
  exact memLp_top_of_bound (hf.aestronglyMeasurable.comp_quasiMeasurePreserving ht) C (ht.ae hb)

private theorem exists_measurable_bounded_representative {f : S → ℝ} (hf : MemLp f ∞ μ) :
    ∃ g : S → ℝ, Measurable g ∧ f =ᵐ[μ] g ∧ ∃ C : ℝ, 0 < C ∧ ∀ s, ‖g s‖ ≤ C := by
  classical
  obtain ⟨C, hC, hb⟩ := exists_ae_norm_bound hf
  let h := hf.aestronglyMeasurable.aemeasurable
  let g (s : S) := min (max (-C) (h.mk f s)) C
  have hm : Measurable g := (measurable_const.max h.measurable_mk).min measurable_const
  refine ⟨g, hm, ?_, C, hC, ?_⟩
  · filter_upwards [hb, h.ae_eq_mk] with s hs he
    rw [Real.norm_eq_abs, abs_le] at hs
    show f s = g s
    dsimp only [g]
    rw [← he, max_eq_right hs.1, min_eq_left hs.2]
  · intro s
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (le_max_left ..) (by linarith), min_le_right ..⟩

/-- The total-variation defect against measurable tests of norm at most one
also bounds the asymptotic defect against any essentially bounded function,
when the underlying translation is nonsingular. -/
theorem tendsto_integral_translate_defect_of_nonsingular
    (ν : I → Measure S) (hac : ∀ i, ν i ≪ μ) {l : Filter I}
    {t : S → S} (ht : QuasiMeasurePreserving t μ μ)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ g : S → ℝ, Measurable g → (∀ s, ‖g s‖ ≤ 1) →
      ‖(∫ s, g (t s) ∂ν i) - ∫ s, g s ∂ν i‖ < ε)
    {f : S → ℝ} (hf : MemLp f ∞ μ) :
    Tendsto (fun i ↦ (∫ s, f (t s) ∂ν i) - ∫ s, f s ∂ν i) l (𝓝 0) := by
  obtain ⟨g, hgm, hfg, C, hC, hb⟩ := exists_measurable_bounded_representative hf
  have hpre : ∀ s, ‖g s / C‖ ≤ 1 := by
    intro s
    simpa only [norm_div, Real.norm_of_nonneg hC.le, div_le_iff₀ hC, one_mul] using hb s
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [h (ε / C) (div_pos hε hC)] with i hi
  have htfg := (ht.ae_eq_comp hfg).filter_mono (hac i).ae_le
  have hg := hi (fun s ↦ g s / C) (hgm.div_const C) hpre
  rw [integral_div, integral_div, ← sub_div, norm_div, Real.norm_of_nonneg hC.le,
    div_lt_div_iff_of_pos_right hC] at hg
  rw [dist_zero_right, integral_congr_ae (hfg.filter_mono (hac i).ae_le)]
  have he : (∫ s, f (t s) ∂ν i) = ∫ s, g (t s) ∂ν i := integral_congr_ae htfg
  rwa [he]

/-- A mean is generated by a net of probabilities if some ultrafilter
extending its index filter gives simultaneous convergence on all L∞ tests. -/
def MeasuredMean.IsGeneratedBy (m : MeasuredMean μ) (ν : I → Measure S) (l : Filter I) : Prop :=
  ∃ q : Ultrafilter I, (q : Filter I) ≤ l ∧ ∀ (f : S → ℝ) (hf : MemLp f ∞ μ),
    Tendsto (fun i ↦ ∫ s, f s ∂ν i) (q : Filter I) (𝓝 (m.value f hf))

theorem MeasuredMean.IsGeneratedBy.translate_value {m : MeasuredMean μ}
    {ν : I → Measure S} {l : Filter I} (hm : m.IsGeneratedBy ν l) (hac : ∀ i, ν i ≪ μ)
    {t : S → S} (ht : QuasiMeasurePreserving t μ μ)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ g : S → ℝ, Measurable g → (∀ s, ‖g s‖ ≤ 1) →
      ‖(∫ s, g (t s) ∂ν i) - ∫ s, g s ∂ν i‖ < ε)
    {f : S → ℝ} (hf : MemLp f ∞ μ) (hft : MemLp (f ∘ t) ∞ μ) :
    m.value (f ∘ t) hft = m.value f hf := by
  obtain ⟨q, hq, hlim⟩ := hm
  have hdiff := (tendsto_integral_translate_defect_of_nonsingular ν hac ht h hf).mono_left hq
  exact sub_eq_zero.1 (tendsto_nhds_unique ((hlim _ hft).sub (hlim _ hf)) hdiff)

variable [Semigroup S]

/-- Right-translation analogue of the left Følner probability condition. -/
def RightFolnerProbabilities (ν : I → Measure S) (l : Filter I) : Prop :=
  ∀ s : S, ∀ ε > 0, ∀ᶠ i in l, ∀ g : S → ℝ, Measurable g →
    (∀ t, ‖g t‖ ≤ 1) → ‖(∫ t, g (t * s) ∂ν i) - ∫ t, g t ∂ν i‖ < ε

/-- Every measured mean generated by a left Følner net is left invariant. -/
theorem MeasuredMean.IsGeneratedBy.leftInvariant {m : MeasuredMean μ}
    {ν : I → Measure S} {l : Filter I} (hm : m.IsGeneratedBy ν l) (hac : ∀ i, ν i ≪ μ)
    (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ) (hν : LeftFolnerProbabilities ν l) :
    m.IsLeftInvariant := by
  intro s f hf hft
  exact hm.translate_value hac (hns s) (hν s) hf hft

/-- Every measured mean generated by a right Følner net is right invariant. -/
theorem MeasuredMean.IsGeneratedBy.rightInvariant {m : MeasuredMean μ}
    {ν : I → Measure S} {l : Filter I} (hm : m.IsGeneratedBy ν l) (hac : ∀ i, ν i ≪ μ)
    (hns : ∀ s : S, QuasiMeasurePreserving (· * s) μ μ) (hν : RightFolnerProbabilities ν l) :
    m.IsRightInvariant := by
  intro s f hf hft
  exact hm.translate_value hac (hns s) (hν s) hf hft

omit [Semigroup S] in
/-- Normalized restrictions are absolutely continuous with respect to the underlying measure. -/
theorem normalizedRestrictedMeasure_absolutelyContinuous (μ : Measure S) (F : Set S) :
    normalizedRestrictedMeasure μ F ≪ μ :=
  Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict

omit [Semigroup S] in
/-- Integration against the normalized restriction is the normalized
block integral used to generate a mean in Section 2.3. -/
theorem normalizedRestrictedMeasure_integral_eq_div (μ : Measure S)
    (F : Set S) (f : S → ℝ) :
    (∫ s, f s ∂normalizedRestrictedMeasure μ F) = (∫ s in F, f s ∂μ) / μ.real F := by
  rw [normalizedRestrictedMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_mul_inv, Measure.real, mul_comm]

/-- The normalized restrictions of a left Følner net of blocks of positive,
finite measure generate left-invariant means on L∞ of the measured semigroup. -/
theorem exists_measuredLeftInvariantMean_of_folnerBlocks (μ : Measure S)
    (F : I → Set S) (hpos : ∀ i, μ (F i) ≠ 0) (hfin : ∀ i, μ (F i) ≠ ∞)
    {l : Filter I} [NeBot l] (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    (hν : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l) :
    ∃ m : MeasuredMean μ, m.IsLeftInvariant ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := by
  obtain ⟨q, hq⟩ := Filter.exists_ultrafilter_le l
  obtain ⟨m, hm⟩ := exists_measuredMean_of_probability_ultrafilter
    (fun i ↦ normalizedRestrictedMeasure μ (F i))
    (fun i ↦ normalizedRestrictedMeasure_probability μ (hpos i) (hfin i))
    (fun i ↦ normalizedRestrictedMeasure_absolutelyContinuous μ (F i)) q
  have hgen : m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := ⟨q, hq, hm⟩
  exact ⟨m, hgen.leftInvariant (fun i ↦ normalizedRestrictedMeasure_absolutelyContinuous μ (F i))
    hns hν, hgen⟩

/-- Right Følner blocks likewise generate right-invariant means. -/
theorem exists_measuredRightInvariantMean_of_folnerBlocks (μ : Measure S)
    (F : I → Set S) (hpos : ∀ i, μ (F i) ≠ 0) (hfin : ∀ i, μ (F i) ≠ ∞)
    {l : Filter I} [NeBot l] (hns : ∀ s : S, QuasiMeasurePreserving (· * s) μ μ)
    (hν : RightFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l) :
    ∃ m : MeasuredMean μ, m.IsRightInvariant ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := by
  obtain ⟨q, hq⟩ := Filter.exists_ultrafilter_le l
  obtain ⟨m, hm⟩ := exists_measuredMean_of_probability_ultrafilter
    (fun i ↦ normalizedRestrictedMeasure μ (F i))
    (fun i ↦ normalizedRestrictedMeasure_probability μ (hpos i) (hfin i))
    (fun i ↦ normalizedRestrictedMeasure_absolutelyContinuous μ (F i)) q
  have hgen : m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := ⟨q, hq, hm⟩
  exact ⟨m, hgen.rightInvariant (fun i ↦ normalizedRestrictedMeasure_absolutelyContinuous μ
    (F i)) hns hν, hgen⟩

/-- The same limit is bi-invariant when the blocks are two-sided Følner
and both translations preserve null sets under preimages. -/
theorem exists_measuredBiInvariantMean_of_folnerBlocks (μ : Measure S)
    (F : I → Set S) (hpos : ∀ i, μ (F i) ≠ 0) (hfin : ∀ i, μ (F i) ≠ ∞)
    {l : Filter I} [NeBot l] (hL : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    (hR : ∀ s : S, QuasiMeasurePreserving (· * s) μ μ)
    (hl : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l)
    (hr : RightFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l) :
    ∃ m : MeasuredMean μ, m.IsLeftInvariant ∧ m.IsRightInvariant ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := by
  obtain ⟨m, hm, hg⟩ := exists_measuredLeftInvariantMean_of_folnerBlocks μ F hpos hfin hL hl
  exact ⟨m, hm, hg.rightInvariant (fun i ↦ normalizedRestrictedMeasure_absolutelyContinuous μ
    (F i)) hR hr, hg⟩

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.FolnerBanachDensities -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/




/-!
# Følner and Banach densities on measured semigroups

The limsup and liminf of the normalized block masses are both masses
assigned by left-invariant means generated by the same net. Their bounds
by the upper and lower Banach densities therefore hold for every left
Følner net of compact blocks.
-/

section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Mixing.JdLGBridge

variable {S I : Type*} [Semigroup S] [MeasurableSpace S] {μ : Measure S}

omit [Semigroup S] in
/-- The normalized restriction evaluates measurable sets by the real
measure ratio used in the definitions of the Følner densities. -/
theorem normalizedRestrictedMeasure_real_eq_div (μ : Measure S) (F : Set S)
    {A : Set S} (hA : MeasurableSet A) :
    (normalizedRestrictedMeasure μ F).real A = (μ.real (A ∩ F)) / (μ.real F) := by
  rw [Measure.real, normalizedRestrictedMeasure, Measure.smul_apply,
    Measure.restrict_apply hA, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact mul_comm _ _

/-- Upper left Banach density defined as the supremum of indicator masses
over the left-invariant means on L∞. -/
noncomputable def MeasuredMean.upperBanachDensity (μ : Measure S) (A : Set S)
    (hA : MeasurableSet A) : ℝ :=
  sSup {r : ℝ | ∃ m : MeasuredMean μ, m.IsLeftInvariant ∧ m.mass A hA = r}

/-- A cluster value of the mass of a measurable set along a left Følner net
is its mass for a generated left-invariant mean. -/
theorem exists_generatedLeftMean_mass_eq_clusterPoint
    (F : I → Set S) (hpos : ∀ i, μ (F i) ≠ 0) (hfin : ∀ i, μ (F i) ≠ ∞)
    {l : Filter I} (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    (hν : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l)
    {A : Set S} (hA : MeasurableSet A) {a : ℝ}
    (ha : MapClusterPt a l (fun i ↦ (normalizedRestrictedMeasure μ (F i)).real A)) :
    ∃ m : MeasuredMean μ, m.IsLeftInvariant ∧ m.mass A hA = a ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := by
  let ν (i : I) := normalizedRestrictedMeasure μ (F i)
  have hp (i : I) : IsProbabilityMeasure (ν i) :=
    normalizedRestrictedMeasure_probability μ (hpos i) (hfin i)
  have hac (i : I) : ν i ≪ μ := normalizedRestrictedMeasure_absolutelyContinuous μ (F i)
  obtain ⟨q, hq, ht⟩ := mapClusterPt_iff_ultrafilter.1 ha
  obtain ⟨m, hm⟩ := exists_measuredMean_of_probability_ultrafilter ν hp hac q
  have hg : m.IsGeneratedBy ν l := ⟨q, hq, hm⟩
  refine ⟨m, hg.leftInvariant hac hns hν, ?_, hg⟩
  refine tendsto_nhds_unique (hm _ (MeasuredMean.memLp_indicator_one hA)) (ht.congr' ?_)
  exact Eventually.of_forall fun i ↦ by
    change (ν i).real A = ∫ s, A.indicator (fun _ ↦ (1 : ℝ)) s ∂ν i
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

section CompactBlocks

variable [TopologicalSpace S] [IsFiniteMeasureOnCompacts μ]

/-- The lower and upper densities of a measurable set along a left Følner
net of compact blocks are realized by generated invariant means. -/
theorem exists_generatedLeftMeans_mass_eq_folner_densities
    (F : I → Set S) (hF : ∀ i, IsCompact (F i)) (hpos : ∀ i, μ (F i) ≠ 0)
    {l : Filter I} [NeBot l] (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    (hν : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l)
    {A : Set S} (hA : MeasurableSet A) :
    let d (i : I) := (μ.real (A ∩ F i)) / (μ.real (F i))
    (∃ m : MeasuredMean μ, m.IsLeftInvariant ∧ m.mass A hA = liminf d l ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l) ∧
    (∃ m : MeasuredMean μ, m.IsLeftInvariant ∧ m.mass A hA = limsup d l ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l) := by
  dsimp only
  simp_rw [← normalizedRestrictedMeasure_real_eq_div μ _ hA]
  let ν (i : I) := normalizedRestrictedMeasure μ (F i)
  let d (i : I) := (ν i).real A
  have hfin (i : I) : μ (F i) ≠ ∞ := (hF i).measure_ne_top
  have hd₁ (i : I) : d i ≤ 1 := by
    let : IsProbabilityMeasure (ν i) := normalizedRestrictedMeasure_probability μ (hpos i) (hfin i)
    exact measureReal_le_one
  have hd₀ (i : I) : 0 ≤ d i := measureReal_nonneg
  have hu : IsBoundedUnder (· ≤ ·) l d :=
    ⟨1, show ∀ᶠ i in l, d i ≤ 1 from Eventually.of_forall hd₁⟩
  have hl : IsBoundedUnder (· ≥ ·) l d :=
    ⟨0, show ∀ᶠ i in l, 0 ≤ d i from Eventually.of_forall hd₀⟩
  exact ⟨exists_generatedLeftMean_mass_eq_clusterPoint F hpos hfin hns hν hA
      (MapClusterPt.liminf hu.isCoboundedUnder_ge hl),
    exists_generatedLeftMean_mass_eq_clusterPoint F hpos hfin hns hν hA
      (MapClusterPt.limsup hl.isCoboundedUnder_le hu)⟩

/-- The lower left Banach density bounds the lower density along each
left Følner net from below, and the upper left Banach density bounds its
upper density from above. -/
theorem folnerBlock_densities_compare_Banach
    (F : I → Set S) (hF : ∀ i, IsCompact (F i)) (hpos : ∀ i, μ (F i) ≠ 0)
    {l : Filter I} [NeBot l] (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    (hν : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l)
    {A : Set S} (hA : MeasurableSet A) :
    let d (i : I) := (μ.real (A ∩ F i)) / (μ.real (F i))
    MeasuredMean.lowerBanachDensity (measure := μ) A hA ≤ liminf d l ∧
      limsup d l ≤ MeasuredMean.upperBanachDensity μ A hA := by
  dsimp only
  obtain ⟨⟨m, hm, hml, _⟩, n, hn, hnu, _⟩ :=
    exists_generatedLeftMeans_mass_eq_folner_densities F hF hpos hns hν hA
  constructor
  · rw [← hml, MeasuredMean.lowerBanachDensity]
    exact csInf_le ⟨0, fun _ ⟨k, _, hk⟩ ↦ hk ▸ k.mass_nonneg hA⟩ ⟨m, hm, rfl⟩
  · rw [← hnu, MeasuredMean.upperBanachDensity]
    exact le_csSup ⟨1, fun _ ⟨k, _, hk⟩ ↦ hk ▸ k.mass_le_one hA⟩ ⟨n, hn, rfl⟩

end CompactBlocks

universe u

variable [TopologicalSpace S]

/-- A compact left Følner net on the underlying measured semigroup.
The index filter is proper and each block has positive measure. -/
structure CompactLeftFolnerNet (μ : Measure S) (I : Type u) where
  indexFilter : Filter I
  proper : NeBot indexFilter
  block : I → Set S
  isCompact : ∀ i, IsCompact (block i)
  measure_ne_zero : ∀ i, μ (block i) ≠ 0
  folner : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (block i)) indexFilter

/-- Lower left Følner density as the infimum of lower densities over all
left Følner nets in the indicated universe of index types. -/
noncomputable def lowerFolnerDensity (μ : Measure S) (A : Set S) : ℝ :=
  ⨅ N : (Σ I : Type u, CompactLeftFolnerNet μ I),
    liminf (fun i ↦ (μ.real (A ∩ N.2.block i)) / μ.real (N.2.block i)) N.2.indexFilter

/-- Upper left Følner density as the supremum of upper densities over all
left Følner nets in the indicated universe of index types. -/
noncomputable def upperFolnerDensity (μ : Measure S) (A : Set S) : ℝ :=
  ⨆ N : (Σ I : Type u, CompactLeftFolnerNet μ I),
    limsup (fun i ↦ (μ.real (A ∩ N.2.block i)) / μ.real (N.2.block i)) N.2.indexFilter

/-- The comparison between Følner and Banach densities in Section 2.3,
with the Følner densities taken over every compact left Følner net. -/
theorem folner_densities_compare_Banach [IsFiniteMeasureOnCompacts μ]
    [Nonempty (Σ I : Type u, CompactLeftFolnerNet μ I)]
    (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    {A : Set S} (hA : MeasurableSet A) :
    MeasuredMean.lowerBanachDensity (measure := μ) A hA ≤ lowerFolnerDensity.{u} μ A ∧
      upperFolnerDensity.{u} μ A ≤ MeasuredMean.upperBanachDensity μ A hA := by
  have h (N : Σ I : Type u, CompactLeftFolnerNet μ I) :=
    @folnerBlock_densities_compare_Banach _ N.1 _ _ μ _ _ N.2.block N.2.isCompact
      N.2.measure_ne_zero N.2.indexFilter N.2.proper hns N.2.folner A hA
  exact ⟨le_ciInf fun N ↦ (h N).1, ciSup_le fun N ↦ (h N).2⟩

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.DiscreteFolnerVariation -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# Total-variation defect of a finite counting block

A translation need only be a function, possibly identifying points of the
block. Choose one preimage for each point common to the original block and
its translated image. These paired terms cancel in the difference of the
averages. The remaining terms attain the total-variation bound when tested
by the sign of the complement of the translated image in the original block.
-/

section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology symmDiff

namespace Mixing.JdLGBridge

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Integration over a normalized finite counting block equals its ordinary
finite average. -/
theorem integral_normalizedCountingBlock (F : Finset S) (g : S → ℝ) :
    (∫ s, g s ∂normalizedRestrictedMeasure Measure.count (F : Set S)) =
      (∑ s ∈ F, g s) / (F.card : ℝ) := by
  have hi : IntegrableOn g (F : Set S) Measure.count := by
    rw [← (F : Set S).biUnion_of_singleton]
    apply integrableOn_finset_iUnion.2
    intro s _
    exact integrableOn_singleton (by finiteness) (by rw [Measure.count_singleton]; norm_num)
  rw [normalizedRestrictedMeasure_integral_eq_div, setIntegral_finset _ hi,
    Measure.real, Measure.count_apply_finset, ENNReal.toReal_natCast]
  simp only [count_real_singleton, one_smul]

variable [DecidableEq S]

omit [DecidableEq S] in
/-- A nonempty finite counting block gives a probability measure. -/
theorem normalizedCountingBlock_probability (F : Finset S) (hF : F.Nonempty) :
    IsProbabilityMeasure (normalizedRestrictedMeasure Measure.count (F : Set S)) :=
  normalizedRestrictedMeasure_probability Measure.count
    (by rw [Measure.count_apply_finset]; exact_mod_cast hF.card_ne_zero)
    (by rw [Measure.count_apply_finset]; exact ENNReal.natCast_ne_top _)

/-- The total-variation norm, expressed as the maximum normalized integral
defect over all real measurable tests of norm at most one, is twice the
proportion of the original finite block missing from its translated image. -/
theorem isGreatest_countingBlock_translation_defect
    (F : Finset S) (hF : F.Nonempty) (t : S → S) :
    let ν := normalizedRestrictedMeasure Measure.count (F : Set S)
    IsGreatest {r : ℝ | ∃ g : S → ℝ, Measurable g ∧ (∀ s, ‖g s‖ ≤ 1) ∧
      ‖(∫ s, g (t s) ∂ν) - ∫ s, g s ∂ν‖ = r}
      (2 * ((F \ F.image t).card : ℝ) / (F.card : ℝ)) := by
  classical
  let : Nonempty S := ⟨hF.choose⟩
  let G := F ∩ F.image t
  let u := invFunOn t (F : Set S)
  let P := G.image u
  let D := F \ F.image t
  have hinv (y : S) (hy : y ∈ G) : u y ∈ F ∧ t (u y) = y := by
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hy).2
    exact invFunOn_pos ⟨x, hx, hxy⟩
  have hinj : Set.InjOn u (G : Set S) := by
    intro x hx y hy he
    rw [← (hinv x hx).2, ← (hinv y hy).2, he]
  have hPF : P ⊆ F := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (hinv y hy).1
  have hG : F \ G = D := Finset.sdiff_inter_self_left _ _
  have hc : (F \ P).card = D.card := by
    rw [← hG, Finset.card_sdiff_of_subset hPF,
      Finset.card_sdiff_of_subset Finset.inter_subset_left,
      Finset.card_image_of_injOn hinj]
  have hsum (g : S → ℝ) : (∑ x ∈ F, g (t x)) - (∑ x ∈ F, g x) =
      (∑ x ∈ F \ P, g (t x)) - (∑ x ∈ D, g x) := by
    have hs : (∑ x ∈ P, g (t x)) = ∑ y ∈ G, g y := by
      change (∑ x ∈ G.image u, g (t x)) = _
      rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
      exact Finset.sum_congr rfl (fun y hy ↦ congrArg g (hinv y hy).2)
    rw [← hG]
    linarith [Finset.sum_sdiff (f := fun x ↦ g (t x)) hPF,
      Finset.sum_sdiff (f := g) (Finset.inter_subset_left : G ⊆ F)]
  have hn (g : S → ℝ) :
      ‖(∫ s, g (t s) ∂normalizedRestrictedMeasure Measure.count (F : Set S)) -
        ∫ s, g s ∂normalizedRestrictedMeasure Measure.count (F : Set S)‖ =
      ‖(∑ x ∈ F \ P, g (t x)) - ∑ x ∈ D, g x‖ / (F.card : ℝ) := by
    rw [integral_normalizedCountingBlock, integral_normalizedCountingBlock,
      ← sub_div, hsum g, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hb (K : Finset S) (g : S → ℝ) (hg : ∀ x, ‖g x‖ ≤ 1) :
      ‖∑ s ∈ K, g s‖ ≤ (K.card : ℝ) := calc
    _ ≤ ∑ s ∈ K, ‖g s‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ K, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ hg s
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  constructor
  · let g (s : S) : ℝ := if s ∈ D then -1 else 1
    refine ⟨g, Measurable.of_discrete, fun s ↦ ?_, ?_⟩
    · by_cases hs : s ∈ D <;> simp [g, hs]
    · rw [hn]
      have hpos : (∑ x ∈ F \ P, g (t x)) = ((F \ P).card : ℝ) := by
        calc
          _ = ∑ _x ∈ F \ P, (1 : ℝ) := Finset.sum_congr rfl fun x hx ↦ by
            have ht : t x ∈ F.image t := Finset.mem_image_of_mem t (Finset.mem_sdiff.1 hx).1
            have hd : t x ∉ D := fun h ↦ (Finset.mem_sdiff.1 h).2 ht
            simp [g, hd]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hneg : (∑ x ∈ D, g x) = -(D.card : ℝ) := by
        calc
          _ = ∑ _x ∈ D, (-1 : ℝ) := Finset.sum_congr rfl fun x hx ↦ by simp [g, hx]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hpos, hneg, hc, sub_neg_eq_add,
        Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      congr 1
      ring
  · rintro r ⟨g, _, hg, rfl⟩
    rw [hn]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    have h₁ := hb (F \ P) (g ∘ t) (fun x ↦ hg (t x))
    have h₂ := hb D g hg
    change ‖∑ x ∈ F \ P, g (t x)‖ ≤ ((F \ P).card : ℝ) at h₁
    rw [hc] at h₁
    change _ ≤ 2 * (D.card : ℝ)
    linarith

omit [DiscreteMeasurableSpace S] [DecidableEq S] in
private theorem integral_sign_indicator (ν : Measure S) [IsProbabilityMeasure ν]
    {A : Set S} (hA : MeasurableSet A) :
    (∫ s, 2 * A.indicator (fun _ ↦ (1 : ℝ)) s - 1 ∂ν) = 2 * ν.real A - 1 := by
  have hI := (integrable_const (1 : ℝ) : Integrable (fun _ : S ↦ (1 : ℝ)) ν).indicator hA
  rw [integral_sub (hI.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator hA, setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul,
    probReal_univ, one_mul, mul_one]

/-- The Hahn–Jordan total variation of the difference between the
translated counting probability and the original counting probability. -/
theorem countingBlock_totalVariation_map_sub
    (F : Finset S) (hF : F.Nonempty) (t : S → S) :
    let ν := normalizedRestrictedMeasure Measure.count (F : Set S)
    letI : IsProbabilityMeasure ν := normalizedCountingBlock_probability F hF
    ((ν.map t).toSignedMeasure - ν.toSignedMeasure).totalVariation.real univ =
      2 * ((F \ F.image t).card : ℝ) / (F.card : ℝ) := by
  classical
  let ν := normalizedRestrictedMeasure Measure.count (F : Set S)
  have hcount : IsProbabilityMeasure ν := normalizedCountingBlock_probability F hF
  let : IsProbabilityMeasure ν := hcount
  let θ := ν.map t
  have htm : Measurable t := Measurable.of_discrete
  let : IsProbabilityMeasure θ := (Measure.isProbabilityMeasure_map_iff htm.aemeasurable).2 hcount
  let σ := θ.toSignedMeasure - ν.toSignedMeasure
  let D := F \ F.image t
  have hσ (A : Set S) : σ A = θ.real A - ν.real A :=
    Measure.toSignedMeasure_sub_apply MeasurableSet.of_discrete
  have hsum (A : Set S) : σ A + σ Aᶜ = 0 := by
    rw [← σ.of_union disjoint_compl_right MeasurableSet.of_discrete MeasurableSet.of_discrete,
      union_compl_self, hσ, probReal_univ, probReal_univ, sub_self]
  change σ.totalVariation.real univ = 2 * (D.card : ℝ) / (F.card : ℝ)
  apply le_antisymm
  · obtain ⟨A, hA, hAp, hAn, hpos, hneg⟩ := σ.toJordanDecomposition_spec
    have hvar : σ.totalVariation.real univ = 2 * σ A := by
      rw [SignedMeasure.totalVariation, measureReal_add_apply, hpos, hneg,
        σ.toMeasureOfZeroLE_real_apply hAp hA MeasurableSet.univ,
        σ.toMeasureOfLEZero_real_apply hAn hA.compl MeasurableSet.univ, inter_univ, inter_univ]
      linarith [hsum A]
    let g (s : S) : ℝ := 2 * A.indicator (fun _ ↦ (1 : ℝ)) s - 1
    have hg (s : S) : ‖g s‖ ≤ 1 := by
      by_cases hs : s ∈ A <;> norm_num [g, hs]
    have he : ‖(∫ s, g (t s) ∂ν) - ∫ s, g s ∂ν‖ = σ.totalVariation.real univ := by
      have hgm : Measurable g := Measurable.of_discrete
      rw [← integral_map htm.aemeasurable hgm.aestronglyMeasurable]
      change ‖(∫ s, g s ∂θ) - ∫ s, g s ∂ν‖ = _
      dsimp only [g]
      rw [integral_sign_indicator θ hA, integral_sign_indicator ν hA, hvar, hσ]
      have hpos' := σ.nonneg_of_zero_le_restrict hAp
      rw [hσ] at hpos'
      rw [Real.norm_of_nonneg (by linarith)]
      ring
    exact (isGreatest_countingBlock_translation_defect F hF t).2
      ⟨g, Measurable.of_discrete, hg, he⟩
  · let B : Set S := D
    have hB : MeasurableSet B := MeasurableSet.of_discrete
    have hBD (s : S) (hs : s ∈ F) : t s ∉ B :=
      fun hd ↦ (Finset.mem_sdiff.1 hd).2 (Finset.mem_image_of_mem t hs)
    have hθB : θ.real B = 0 := by
      rw [Measure.real, Measure.map_apply htm hB]
      have hpre : (t ⁻¹' B) ∩ (F : Set S) = ∅ :=
        eq_empty_iff_forall_notMem.2 fun s hs ↦ hBD s hs.2 hs.1
      change (normalizedRestrictedMeasure Measure.count (F : Set S) (t ⁻¹' B)).toReal = 0
      rw [normalizedRestrictedMeasure, Measure.smul_apply, Measure.restrict_apply (htm hB), hpre,
        measure_empty, smul_zero, ENNReal.toReal_zero]
    have hνB : ν.real B = (D.card : ℝ) / (F.card : ℝ) := by
      rw [normalizedRestrictedMeasure_real_eq_div Measure.count (F : Set S) hB,
        inter_eq_left.2 (show B ⊆ (F : Set S) from Finset.sdiff_subset)]
      simp only [B, Measure.real, Measure.count_apply_finset, ENNReal.toReal_natCast]
    have hsB : σ B = -ν.real B := by rw [hσ, hθB, zero_sub]
    have hsBc : σ Bᶜ = ν.real B := by linarith [hsum B]
    have hm := add_le_add (σ.norm_le_totalVariation B) (σ.norm_le_totalVariation Bᶜ)
    rw [hsB, hsBc, norm_neg, Real.norm_of_nonneg measureReal_nonneg,
      measureReal_add_measureReal_compl hB, hνB] at hm
    rwa [mul_div_assoc, two_mul]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- For an injective translation the symmetric-difference cardinality is
twice the number of points missing from the translated image. -/
theorem card_symmDiff_image_eq_two_mul_sdiff
    (F : Finset S) {t : S → S} (ht : Injective t) :
    (F ∆ F.image t).card = 2 * (F \ F.image t).card := by
  have hd : _root_.Disjoint (F \ F.image t) (F.image t \ F) :=
    Finset.disjoint_left.2 fun _ hx hy ↦ (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hy).1
  have hc : (F \ F.image t).card = (F.image t \ F).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.2 (Finset.card_image_of_injective F ht).symm
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd, ← hc, two_mul]

variable {I : Type*} [Semigroup S]

/-- For counting measure, the left Følner probability condition is equivalent
to the strong Følner condition given by the proportion missing from the
left-translated block. No cancellation assumption is needed. -/
theorem leftFolnerProbabilities_counting_iff_strongFolner
    (F : I → Finset S) (hF : ∀ i, (F i).Nonempty) (l : Filter I) :
    LeftFolnerProbabilities
      (fun i ↦ normalizedRestrictedMeasure Measure.count (F i : Set S)) l ↔
    ∀ s : S, Tendsto (fun i ↦ ((F i \ (F i).image (s * ·)).card : ℝ) / (F i).card)
      l (𝓝 0) := by
  let ν (i : I) := normalizedRestrictedMeasure Measure.count (F i : Set S)
  let d (s : S) (i : I) := ((F i \ (F i).image (s * ·)).card : ℝ) / (F i).card
  have hnonneg (s : S) (i : I) : 0 ≤ d s i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmax (s : S) (i : I) := isGreatest_countingBlock_translation_defect (F i) (hF i) (s * ·)
  constructor
  · intro h s
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [h s (2 * ε) (by positivity)] with i hi
    obtain ⟨g, hg, hgn, he⟩ := (hmax s i).1
    have hb := hi g hg hgn
    change ‖(∫ x, g (s * x) ∂ν i) - ∫ x, g x ∂ν i‖ = _ at he
    rw [he, mul_div_assoc] at hb
    change 2 * d s i < 2 * ε at hb
    change dist (d s i) 0 < ε
    rw [dist_zero_right, Real.norm_of_nonneg (hnonneg s i)]
    linarith
  · intro h s ε hε
    filter_upwards [Metric.tendsto_nhds.1 (h s) (ε / 2) (by positivity)] with i hi g hg hgn
    change dist (d s i) 0 < ε / 2 at hi
    rw [dist_zero_right, Real.norm_of_nonneg (hnonneg s i)] at hi
    have hb := (hmax s i).2 ⟨g, hg, hgn, rfl⟩
    rw [mul_div_assoc] at hb
    exact hb.trans_lt (show 2 * d s i < ε by linarith)

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.Largeness -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# Thickly syndetic principal right ideals

Lemma 2.5 of arXiv:2509.24003v3 is proved here using finite intersections of
principal right ideals. The definitions are the finite-set formulations from
Section 2.5.1 of the paper.
-/

section

namespace Mixing.JdLGBridge

variable {S : Type*} [Semigroup S]

/-- Principal right ideals have nonempty pairwise intersection. -/
def IsLeftReversible (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, ∃ x y : S, a * x = b * y

/-- Every finite set has a right translate contained in `A`. -/
def IsThick (A : Set S) : Prop :=
  ∀ F : Finset S, ∃ x : S, ∀ a ∈ F, a * x ∈ A

/-- A nonempty finite union of left preimages of `A` is thick. -/
def IsPiecewiseSyndetic (A : Set S) : Prop :=
  ∃ H : Finset S, H.Nonempty ∧ IsThick {x | ∃ h ∈ H, h * x ∈ A}

/-- A set is thickly syndetic when it meets every piecewise syndetic set. -/
def IsThicklySyndetic (A : Set S) : Prop :=
  ∀ B : Set S, IsPiecewiseSyndetic B → (A ∩ B).Nonempty

theorem IsPiecewiseSyndetic.mono {A B : Set S} (hA : IsPiecewiseSyndetic A) (hAB : A ⊆ B) :
    IsPiecewiseSyndetic B := by
  obtain ⟨H, hH, hthick⟩ := hA
  refine ⟨H, hH, fun F ↦ ?_⟩
  obtain ⟨x, hx⟩ := hthick F
  refine ⟨x, fun a ha ↦ ?_⟩
  obtain ⟨h, hh, hm⟩ := hx a ha
  exact ⟨h, hh, hAB hm⟩

private theorem exists_common_right_multiple [Nonempty S] (hreversible : IsLeftReversible S)
    (F : Finset S) : ∃ x : S, ∀ a ∈ F, ∃ y : S, x = a * y := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary S, by simp⟩
  | @insert a F _ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨u, v, huv⟩ := hreversible x a
    refine ⟨x * u, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨v, huv⟩
    · obtain ⟨w, hw⟩ := hx b hb
      exact ⟨w * u, by rw [hw, mul_assoc]⟩

/-- Lemma 2.5, first conclusion. The complement of a principal right ideal of
a left reversible semigroup is never piecewise syndetic. -/
theorem not_piecewiseSyndetic_compl_principal_right_ideal
    (hreversible : IsLeftReversible S) (a : S) :
    ¬ IsPiecewiseSyndetic (Set.range (fun x : S ↦ a * x))ᶜ := by
  classical
  let : Nonempty S := ⟨a⟩
  intro hpiecewise
  obtain ⟨H, _, hthick⟩ := hpiecewise
  have hright (h : S) : ∃ t : S, h * t ∈ Set.range (fun x : S ↦ a * x) := by
    obtain ⟨u, v, huv⟩ := hreversible h a
    exact ⟨u, v, huv.symm⟩
  let t := fun h ↦ (hright h).choose
  have ht (h : S) := (hright h).choose_spec
  obtain ⟨r, hr⟩ := exists_common_right_multiple hreversible (H.image t)
  obtain ⟨x, hx⟩ := hthick {r}
  obtain ⟨h, hh, hbad⟩ := hx r (Finset.mem_singleton_self r)
  obtain ⟨u, hu⟩ := hr (t h) (Finset.mem_image_of_mem t hh)
  obtain ⟨v, hv⟩ := ht h
  change a * v = h * t h at hv
  apply hbad
  refine ⟨v * (u * x), ?_⟩
  calc
    a * (v * (u * x)) = (a * v) * (u * x) := (mul_assoc _ _ _).symm
    _ = (h * t h) * (u * x) := by rw [hv]
    _ = h * ((t h * u) * x) := by simp only [mul_assoc]
    _ = h * (r * x) := by rw [← hu]

/-- Lemma 2.5, second conclusion. A principal right ideal is thickly syndetic
in a left reversible semigroup. -/
theorem thicklySyndetic_principal_right_ideal (hreversible : IsLeftReversible S) (a : S) :
    IsThicklySyndetic (Set.range (fun x : S ↦ a * x)) := by
  intro B hB
  by_contra hnone
  have hsub : B ⊆ (Set.range (fun x : S ↦ a * x))ᶜ :=
    fun b hb ha ↦ hnone ⟨b, ha, hb⟩
  exact not_piecewiseSyndetic_compl_principal_right_ideal hreversible a (hB.mono hsub)

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.Ultrafilters -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# Ultrafilter limits of semigroup homomorphisms

The compact semigroup extension used in Section 5 of Barthmann, Farhangi and
Kuznetsova, arXiv:2509.24003v3.
-/

section

open Filter Set
open scoped Topology

namespace Mixing.JdLGBridge

/-- The Stone–Čech product of ultrafilters on a discrete semigroup. -/
scoped instance ultrafilterSemigroup {S : Type*} [Semigroup S] : Semigroup (Ultrafilter S) :=
  Ultrafilter.semigroup

/-- Evaluation of the Stone–Čech extension gives the ultrafilter limit. -/
theorem tendsto_ultrafilterExtend {S T : Type*} [TopologicalSpace T] [T2Space T]
    [CompactSpace T] (f : S → T) (p : Ultrafilter S) :
    Tendsto f (p : Filter S) (𝓝 (Ultrafilter.extend f p)) :=
  ultrafilter_extend_eq_iff.mp rfl

/-- The extension to ultrafilters of a homomorphism into a compact Hausdorff semitopological
semigroup is multiplicative. -/
theorem ultrafilterExtend_mul {S T : Type*} [Semigroup S] [Semigroup T] [TopologicalSpace T]
    [T2Space T] [CompactSpace T] (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) (p q : Ultrafilter S) :
    Ultrafilter.extend f (p * q) = Ultrafilter.extend f p * Ultrafilter.extend f q := by
  apply ultrafilter_extend_eq_iff.mpr
  change Tendsto f ((p * q : Ultrafilter S) : Filter S) _
  rw [Filter.tendsto_def]
  intro neighborhood hNeighborhood
  obtain ⟨U, hSubset, hOpen, hProduct⟩ := mem_nhds_iff.mp hNeighborhood
  change ∀ᶠ s in ((p * q : Ultrafilter S) : Filter S), f s ∈ neighborhood
  rw [Ultrafilter.eventually_mul]
  have hOuter : ∀ᶠ x in (p : Filter S), f x * Ultrafilter.extend f q ∈ U :=
    (((continuousRight _).tendsto _).comp (tendsto_ultrafilterExtend f p)).eventually
      (hOpen.mem_nhds hProduct)
  filter_upwards [hOuter] with x hx
  have hInner : ∀ᶠ y in (q : Filter S), f x * f y ∈ U :=
    (((continuousLeft _).tendsto _).comp (tendsto_ultrafilterExtend f q)).eventually
      (hOpen.mem_nhds hx)
  filter_upwards [hInner] with y hy
  rw [map_mul]
  exact hSubset hy

/-- The Stone–Čech extension is onto a compact Hausdorff target if the original map has
dense range. -/
theorem surjective_ultrafilterExtend {S T : Type*} [TopologicalSpace T] [T2Space T]
    [CompactSpace T] (f : S → T) (hDense : DenseRange f) :
    Function.Surjective (Ultrafilter.extend f) := by
  have hClosed : IsClosed (range (Ultrafilter.extend f)) :=
    (isCompact_range (continuous_ultrafilter_extend f)).isClosed
  have hSubset : range f ⊆ range (Ultrafilter.extend f) := by
    rintro _ ⟨s, rfl⟩
    exact ⟨pure s, ultrafilter_extend_pure f s⟩
  exact fun x ↦ closure_minimal hSubset hClosed (hDense x)

/-- The compact semigroup limit map as a multiplicative homomorphism. -/
noncomputable def ultrafilterExtension {S T : Type*} [Semigroup S] [Semigroup T]
    [TopologicalSpace T] [T2Space T] [CompactSpace T]
    (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) : Ultrafilter S →ₙ* T where
  toFun := Ultrafilter.extend f
  map_mul' := ultrafilterExtend_mul continuousLeft continuousRight f

section SmallestIdeal

variable {M : Type*} [Semigroup M]

/-- Stability of a set under arbitrary multiplication from either side. -/
def IsTwoSidedIdeal (I : Set M) : Prop :=
  LeftIdeal I ∧ ∀ ⦃a⦄, a ∈ I → ∀ b, a * b ∈ I

/-- The intersection of all nonempty two-sided ideals. In the compact Hausdorff setting of
Section 5 this is a nonempty two-sided ideal, as proved below. -/
def smallestIdeal (M : Type*) [Semigroup M] : Set M :=
  {a | ∀ I : Set M, I.Nonempty → IsTwoSidedIdeal I → a ∈ I}

/-- A point of the smallest ideal belongs to every nonempty two-sided ideal. -/
theorem smallestIdeal_subset {I : Set M} (hNonempty : I.Nonempty) (hIdeal : IsTwoSidedIdeal I) :
    smallestIdeal M ⊆ I := fun _ hx ↦ hx I hNonempty hIdeal

/-- The intersection defining the smallest ideal is stable under both multiplications. -/
theorem smallestIdeal_isTwoSidedIdeal : IsTwoSidedIdeal (smallestIdeal M) := by
  constructor
  · intro a b hb I hNonempty hIdeal
    exact hIdeal.1 a (hb I hNonempty hIdeal)
  · intro a ha b I hNonempty hIdeal
    exact hIdeal.2 (ha I hNonempty hIdeal) b

/-- Every minimal left ideal lies in the smallest two-sided ideal. -/
theorem minimalLeftIdeal_subset_smallestIdeal {L : Set M} (hL : MinimalLeftIdeal L) :
    L ⊆ smallestIdeal M := by
  intro x hx I hNonempty hIdeal
  obtain ⟨a, ha⟩ := hNonempty
  have hRange : range (· * (a * x)) = L :=
    principal_eq_of_minimalLeftIdeal hL (hL.2.1 a hx)
  have hxRange : x ∈ range (· * (a * x)) := hRange.symm ▸ hx
  obtain ⟨b, hb⟩ := hxRange
  exact hb ▸ hIdeal.1 b (hIdeal.2 ha x)

/-- The smallest two-sided ideal of a compact Hausdorff right topological semigroup
contains an idempotent. -/
theorem exists_idempotent_in_smallestIdeal [Nonempty M] [TopologicalSpace M] [T2Space M]
    [CompactSpace M] (continuousRight : ∀ b : M, Continuous (· * b)) :
    ∃ p ∈ smallestIdeal M, p * p = p := by
  obtain ⟨L, hCompact, hL⟩ := exists_compact_minimalLeftIdeal continuousRight
  obtain ⟨p, hp, hIdempotent⟩ := exists_idempotent_in_compact_subsemigroup continuousRight
    L hL.1 hCompact fun a _ _ hb ↦ hL.2.1 a hb
  exact ⟨p, minimalLeftIdeal_subset_smallestIdeal hL hp, hIdempotent⟩

/-- Each point of the smallest two-sided ideal belongs to a compact minimal left ideal. -/
theorem exists_compact_minimalLeftIdeal_of_mem_smallestIdeal [Nonempty M] [TopologicalSpace M]
    [T2Space M] [CompactSpace M] (continuousRight : ∀ b : M, Continuous (· * b))
    {p : M} (hp : p ∈ smallestIdeal M) :
    ∃ L : Set M, IsCompact L ∧ MinimalLeftIdeal L ∧ p ∈ L := by
  obtain ⟨L, hCompact, hL⟩ := exists_compact_minimalLeftIdeal continuousRight
  let I : Set M := ⋃ t : M, (· * t) '' L
  obtain ⟨a, ha⟩ := hL.1
  have hNonempty : I.Nonempty := ⟨a * a, mem_iUnion.mpr ⟨a, ⟨a, ha, rfl⟩⟩⟩
  have hIdeal : IsTwoSidedIdeal I := by
    constructor
    · intro x y hy
      obtain ⟨t, a, ha, rfl⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨t, x * a, hL.2.1 x ha, mul_assoc x a t⟩
    · intro y hy x
      obtain ⟨t, a, ha, rfl⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨t * x, a, ha, (mul_assoc a t x).symm⟩
  obtain ⟨t, ht⟩ := mem_iUnion.mp (smallestIdeal_subset hNonempty hIdeal hp)
  exact ⟨(· * t) '' L, hCompact.image (continuousRight t), minimalLeftIdeal_image hL t, ht⟩

end SmallestIdeal

/-- There is a minimal idempotent ultrafilter on every nonempty discrete semigroup. -/
theorem exists_idempotent_ultrafilter_in_smallestIdeal {S : Type*} [Semigroup S] [Nonempty S] :
    ∃ p ∈ smallestIdeal (Ultrafilter S), p * p = p := by
  let : Nonempty (Ultrafilter S) := ⟨pure (Classical.choice ‹Nonempty S›)⟩
  exact exists_idempotent_in_smallestIdeal Ultrafilter.continuous_mul_left

section GroupIdeal

variable {S T : Type*} [Semigroup S] [Semigroup T] [TopologicalSpace T]
  [CompactSpace T] [T2Space T]

/-- A group ideal of a compact Hausdorff semigroup with continuous right translations
is closed, as it is the image of the entire semigroup under multiplication by the identity. -/
theorem GroupIdeal.isClosed_carrier (K : GroupIdeal T)
    (continuousRight : ∀ b : T, Continuous (· * b)) : IsClosed K.carrier := by
  have hRange : range (· * K.identity) = K.carrier := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ K.mul_mem_left y K.identity_mem,
      fun hx ↦ ⟨x, K.mul_identity hx⟩⟩
  rw [← hRange]
  exact (isCompact_range (continuousRight K.identity)).isClosed

/-- The image of the closure of the smallest ideal of the Stone–Čech semigroup
is the group ideal of the target. -/
theorem GroupIdeal.ultrafilterExtend_mem_of_mem_closure_smallestIdeal
    (K : GroupIdeal T) (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) (hDense : DenseRange f)
    {p : Ultrafilter S} (hp : p ∈ closure (smallestIdeal (Ultrafilter S))) :
    Ultrafilter.extend f p ∈ K.carrier := by
  let φ := ultrafilterExtension continuousLeft continuousRight f
  have hNonempty : (φ ⁻¹' K.carrier).Nonempty := by
    obtain ⟨q, hq⟩ := surjective_ultrafilterExtend f hDense K.identity
    refine ⟨q, ?_⟩
    change Ultrafilter.extend f q ∈ K.carrier
    rw [hq]
    exact K.identity_mem
  have hIdeal : IsTwoSidedIdeal (φ ⁻¹' K.carrier) := by
    constructor
    · intro a b hb
      change φ (a * b) ∈ K.carrier
      rw [map_mul]
      exact K.mul_mem_left _ hb
    · intro a ha b
      change φ (a * b) ∈ K.carrier
      rw [map_mul]
      exact K.mul_mem_right ha _
  exact closure_minimal (smallestIdeal_subset hNonempty hIdeal)
    ((K.isClosed_carrier continuousRight).preimage (continuous_ultrafilter_extend f)) hp

/-- Theorem 5.2(i) in the compact operator-semigroup formulation: an idempotent in
the closure of the smallest ideal converges to the identity of the group ideal. -/
theorem GroupIdeal.ultrafilterExtend_eq_identity_of_idempotent
    (K : GroupIdeal T) (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) (hDense : DenseRange f)
    {p : Ultrafilter S} (hp : p ∈ closure (smallestIdeal (Ultrafilter S))) (hpp : p * p = p) :
    Ultrafilter.extend f p = K.identity := by
  apply K.eq_identity_of_idempotent
    (K.ultrafilterExtend_mem_of_mem_closure_smallestIdeal continuousLeft continuousRight f
      hDense hp)
  rw [← ultrafilterExtend_mul continuousLeft continuousRight f, hpp]

/-- The ultrafilter convergence statement in Theorem 5.2(i). -/
theorem GroupIdeal.tendsto_identity_of_idempotent
    (K : GroupIdeal T) (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) (hDense : DenseRange f)
    {p : Ultrafilter S} (hp : p ∈ closure (smallestIdeal (Ultrafilter S))) (hpp : p * p = p) :
    Tendsto f (p : Filter S) (𝓝 K.identity) := by
  rw [← K.ultrafilterExtend_eq_identity_of_idempotent continuousLeft continuousRight f
    hDense hp hpp]
  exact tendsto_ultrafilterExtend f p

/-- The image of every idempotent ultrafilter under the compact group retraction is its
identity. This is the semigroup step in Lemma 5.1(i). -/
theorem GroupIdeal.groupRetraction_ultrafilterExtend_eq_one_of_idempotent
    (K : GroupIdeal T) (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T)
    {p : Ultrafilter S} (hp : p * p = p) :
    K.groupRetraction (Ultrafilter.extend f p) = 1 := by
  have h := congrArg K.groupRetraction
    ((ultrafilterExtend_mul continuousLeft continuousRight f p p).symm.trans
      (congrArg (Ultrafilter.extend f) hp))
  rw [map_mul] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

end GroupIdeal

section IP

variable {S : Type*} [Semigroup S]

/-- An IP set contains all nonempty ordered finite products of an infinite sequence. -/
def IsIP (A : Set S) : Prop := ∃ a : Stream' S, ∀ s, Hindman.FP a s → s ∈ A

/-- An IP-star set meets every IP set. -/
def IsIPStar (A : Set S) : Prop := ∀ B : Set S, IsIP B → (A ∩ B).Nonempty

/-- The idempotent-ultrafilter characterization of IP sets from Section 2.5.1. -/
theorem isIP_iff_exists_idempotent_mem {A : Set S} :
    IsIP A ↔ ∃ p : Ultrafilter S, p * p = p ∧ A ∈ p := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨p, hp, hProducts⟩ := Hindman.exists_idempotent_ultrafilter_le_FP a
    exact ⟨p, hp, hProducts.mono fun s hs ↦ ha s hs⟩
  · rintro ⟨p, hp, hA⟩
    exact Hindman.exists_FP_of_large p hp A hA

/-- The idempotent-ultrafilter characterization of IP-star sets from Section 2.5.1. -/
theorem isIPStar_iff_forall_idempotent_mem {A : Set S} :
    IsIPStar A ↔ ∀ p : Ultrafilter S, p * p = p → A ∈ p := by
  constructor
  · intro h p hp
    by_contra hA
    have hAc : Aᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hA
    obtain ⟨x, hx, hxc⟩ := h Aᶜ (isIP_iff_exists_idempotent_mem.mpr ⟨p, hp, hAc⟩)
    exact hxc hx
  · intro h B hB
    obtain ⟨p, hp, hBp⟩ := isIP_iff_exists_idempotent_mem.mp hB
    exact Ultrafilter.nonempty_of_mem (inter_mem (h p hp) hBp)

end IP

section Syndetic

variable {S : Type*} [Semigroup S]

private theorem mem_pure_mul_iff (s : S) (q : Ultrafilter S) (A : Set S) :
    A ∈ ((pure s : Ultrafilter S) * q) ↔ {t | s * t ∈ A} ∈ q := by
  change (∀ᶠ t in (((pure s : Ultrafilter S) * q) : Filter S), t ∈ A) ↔ _
  rw [Ultrafilter.eventually_mul]
  exact Ultrafilter.mem_pure

private theorem thick_iff_exists_ultrafilter {A : Set S} :
    IsThick A ↔ ∃ q : Ultrafilter S, ∀ a : S, {t | a * t ∈ A} ∈ q := by
  constructor
  · intro hThick
    classical
    let translate (a : S) : Set S := {t | a * t ∈ A}
    have hFinite (F : Finset (Set S)) (hF : (F : Set (Set S)) ⊆ range translate) :
        (⋂₀ (F : Set (Set S))).Nonempty := by
      have hPreimage (B : F) : ∃ a, translate a = B := hF B.2
      let select (B : F) : S := (hPreimage B).choose
      obtain ⟨x, hx⟩ := hThick (F.attach.image select)
      refine ⟨x, mem_sInter.mpr fun B hB ↦ ?_⟩
      have hSelect : select ⟨B, hB⟩ ∈ F.attach.image select :=
        Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
      have hMem : x ∈ translate (select ⟨B, hB⟩) := hx _ hSelect
      have hEq : translate (select ⟨B, hB⟩) = B := (hPreimage ⟨B, hB⟩).choose_spec
      rwa [hEq] at hMem
    obtain ⟨q, hq⟩ :=
      Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (range translate) hFinite
    exact ⟨q, fun a ↦ hq (mem_range_self a)⟩
  · rintro ⟨q, hq⟩ F
    have h : ∀ᶠ x in (q : Filter S), ∀ a ∈ F, a * x ∈ A :=
      (eventually_all_finset F).mpr fun a _ ↦ hq a
    exact h.exists

/-- The finite-translate definition of piecewise syndeticity agrees with membership in
an ultrafilter in the smallest two-sided ideal. -/
theorem isPiecewiseSyndetic_iff_exists_mem_smallestIdeal [Nonempty S] {A : Set S} :
    IsPiecewiseSyndetic A ↔ ∃ p ∈ smallestIdeal (Ultrafilter S), A ∈ p := by
  constructor
  · rintro ⟨H, _, hThick⟩
    let B : Set S := {x | ∃ s ∈ H, s * x ∈ A}
    obtain ⟨q, hq⟩ := thick_iff_exists_ultrafilter.mp hThick
    obtain ⟨p, hp, _⟩ := exists_idempotent_ultrafilter_in_smallestIdeal (S := S)
    have hpq : p * q ∈ smallestIdeal (Ultrafilter S) := smallestIdeal_isTwoSidedIdeal.2 hp q
    have hB : ∀ᶠ t in ((p * q : Ultrafilter S) : Filter S), ∃ s ∈ H, s * t ∈ A := by
      change ∀ᶠ t in ((p * q : Ultrafilter S) : Filter S), t ∈ B
      rw [Ultrafilter.eventually_mul]
      exact Eventually.of_forall fun s ↦ hq s
    obtain ⟨s, _, hs⟩ := (Ultrafilter.eventually_exists_mem_iff H.finite_toSet).mp hB
    exact ⟨(pure s : Ultrafilter S) * (p * q), smallestIdeal_isTwoSidedIdeal.1 _ hpq,
      (mem_pure_mul_iff _ _ _).mpr hs⟩
  · rintro ⟨p, hp, hA⟩
    let : Nonempty (Ultrafilter S) := ⟨p⟩
    obtain ⟨L, hCompact, hL, hpL⟩ :=
      exists_compact_minimalLeftIdeal_of_mem_smallestIdeal Ultrafilter.continuous_mul_left hp
    let U (s : S) : Set (Ultrafilter S) := {q | {t | s * t ∈ A} ∈ q}
    have hCover : L ⊆ ⋃ s : S, U s := by
      intro q hq
      have hrange : range (· * q) = L := principal_eq_of_minimalLeftIdeal hL hq
      have hpRange : p ∈ range (· * q) := hrange.symm ▸ hpL
      obtain ⟨u, rfl⟩ := hpRange
      have hEventually : ∀ᶠ t in ((u * q : Ultrafilter S) : Filter S), t ∈ A := hA
      rw [Ultrafilter.eventually_mul] at hEventually
      obtain ⟨s, hs⟩ := hEventually.exists
      exact mem_iUnion.mpr ⟨s, hs⟩
    obtain ⟨H, hH⟩ := hCompact.elim_finite_subcover U
      (fun s ↦ ultrafilter_isOpen_basic {t | s * t ∈ A}) hCover
    have hWitness {q : Ultrafilter S} (hq : q ∈ L) :
        ∃ s ∈ H, {t | s * t ∈ A} ∈ q := by
      simpa only [mem_iUnion, U, mem_ofPred_eq, exists_prop] using hH hq
    obtain ⟨s, hs, _⟩ := hWitness hpL
    refine ⟨H, ⟨s, hs⟩, thick_iff_exists_ultrafilter.mpr ⟨p, fun a ↦ ?_⟩⟩
    obtain ⟨b, hb, hba⟩ := hWitness (hL.2.1 (pure a) hpL)
    have hBa : {t | b * (a * t) ∈ A} ∈ p := (mem_pure_mul_iff a p {t | b * t ∈ A}).mp hba
    exact mem_of_superset hBa fun _ h ↦ ⟨b, hb, h⟩

/-- A piecewise syndetic set belongs to an ultrafilter in the closure of the smallest
two-sided ideal, and conversely. -/
theorem isPiecewiseSyndetic_iff_exists_mem_closure_smallestIdeal [Nonempty S] {A : Set S} :
    IsPiecewiseSyndetic A ↔ ∃ p ∈ closure (smallestIdeal (Ultrafilter S)), A ∈ p := by
  rw [isPiecewiseSyndetic_iff_exists_mem_smallestIdeal]
  constructor
  · rintro ⟨p, hp, hA⟩
    exact ⟨p, subset_closure hp, hA⟩
  · rintro ⟨p, hp, hA⟩
    have hNeighborhood : {q : Ultrafilter S | A ∈ q} ∈ 𝓝 p :=
      (ultrafilter_isOpen_basic A).mem_nhds hA
    obtain ⟨q, hAq, hq⟩ := mem_closure_iff_nhds.mp hp _ hNeighborhood
    exact ⟨q, hq, hAq⟩

/-- The ultrafilter characterization of thickly syndetic sets from Section 2.5.1. -/
theorem isThicklySyndetic_iff_forall_mem_closure_smallestIdeal [Nonempty S] {A : Set S} :
    IsThicklySyndetic A ↔ ∀ p ∈ closure (smallestIdeal (Ultrafilter S)), A ∈ p := by
  constructor
  · intro h p hp
    by_contra hA
    have hAc : Aᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hA
    obtain ⟨x, hx, hxc⟩ := h Aᶜ
      (isPiecewiseSyndetic_iff_exists_mem_closure_smallestIdeal.mpr ⟨p, hp, hAc⟩)
    exact hxc hx
  · intro h B hB
    obtain ⟨p, hp, hBp⟩ := isPiecewiseSyndetic_iff_exists_mem_closure_smallestIdeal.mp hB
    exact Ultrafilter.nonempty_of_mem (inter_mem (h p hp) hBp)

end Syndetic

section ReturnTimes

variable {S T X : Type*} [Semigroup S] [Nonempty S] [Semigroup T] [TopologicalSpace T]
  [CompactSpace T] [T2Space T] [TopologicalSpace X] [T2Space X]

/-- The compact semigroup return-time argument from Theorem 5.3(ii). The point `z`
absorbs the entire group ideal if evaluation at its identity gives `z`. -/
theorem GroupIdeal.eval_identity_eq_iff_thicklySyndetic (K : GroupIdeal T)
    (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) (hDense : DenseRange f)
    (g : T → X) (hg : Continuous g) (z : X)
    (hAbsorb : g K.identity = z → ∀ a ∈ K.carrier, g a = z) :
    g K.identity = z ↔ ∀ U : Set X, IsOpen U → z ∈ U → IsThicklySyndetic {s | g (f s) ∈ U} := by
  constructor
  · intro hZero U hOpen hU
    apply isThicklySyndetic_iff_forall_mem_closure_smallestIdeal.mpr
    intro p hp
    have hLimit := (hg.tendsto _).comp (tendsto_ultrafilterExtend f p)
    have hValue : g (Ultrafilter.extend f p) = z := hAbsorb hZero _
      (K.ultrafilterExtend_mem_of_mem_closure_smallestIdeal continuousLeft continuousRight f
        hDense hp)
    rw [hValue] at hLimit
    exact hLimit.eventually (hOpen.mem_nhds hU)
  · intro hReturn
    obtain ⟨p, hp, hpp⟩ := exists_idempotent_ultrafilter_in_smallestIdeal (S := S)
    have hLimit := (hg.tendsto _).comp
      (K.tendsto_identity_of_idempotent continuousLeft continuousRight f
        hDense (subset_closure hp) hpp)
    have hLimit' : Tendsto (g ∘ f) (p : Filter S) (𝓝 z) := by
      rw [Filter.tendsto_def]
      intro U hU
      obtain ⟨V, hVU, hOpen, hz⟩ := mem_nhds_iff.mp hU
      have hVp := isThicklySyndetic_iff_forall_mem_closure_smallestIdeal.mp
        (hReturn V hOpen hz) p (subset_closure hp)
      exact mem_of_superset hVp fun _ h ↦ hVU h
    exact tendsto_nhds_unique hLimit hLimit'

end ReturnTimes

section WeakOperator

variable {S 𝕜 E : Type*} [Semigroup S] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparatingDual 𝕜 E]

/-- Theorem 5.2(i). For a JdLG-admissible representation of a discrete semigroup, an
idempotent in the closure of the smallest ideal converges in the weak operator topology to
the JdLG projection. Its range is the reversible part and its kernel is the almost weakly
stable part. -/
theorem ultrafilter_limit_eq_jdlg_projection {π : S →ₙ* (E →L[𝕜] E)}
    (hπ : IsJdLGAdmissible π) :
    ∃ e : weakOperatorClosure π, IsMinimalIdempotent e ∧
      (∀ p ∈ closure (smallestIdeal (Ultrafilter S)), p * p = p →
        Tendsto (weakRepresentation π) (p : Filter S) (𝓝 (e : E →WOT[𝕜] E))) ∧
      (∀ x : E, IsReversible (closureAction π) x ↔
        x ∈ LinearMap.range (closureAction π e).toLinearMap) ∧
      ∀ x : E, IsAlmostWeaklyStable (closureAction π) x ↔
        x ∈ LinearMap.ker (closureAction π e).toLinearMap := by
  let : CompactSpace (weakOperatorClosure π) := isCompact_iff_compactSpace.mp hπ.1
  obtain ⟨K, _⟩ := exists_groupIdeal_of_admissible hπ
  refine ⟨K.identity, K.isMinimalIdempotent_identity, ?_, K.reversible_iff_mem_range _,
    K.stable_iff_mem_ker _⟩
  intro p hp hpp
  exact (continuous_subtype_val.tendsto K.identity).comp
    (K.tendsto_identity_of_idempotent continuous_const_mul continuous_mul_const
      (closureInclusion π) (denseRange_closureInclusion π) hp hpp)

/-- Theorem 5.3(ii). An orbit returns to every weak neighborhood of zero on a thickly
syndetic set of times exactly when the vector is almost weakly stable. -/
theorem stable_iff_thicklySyndetic_weak_return [Nonempty S] {π : S →ₙ* (E →L[𝕜] E)}
    (hπ : IsJdLGAdmissible π) (x : E) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ U : Set (WeakSpace 𝕜 E), IsOpen U → 0 ∈ U →
        IsThicklySyndetic {s | toWeakSpace 𝕜 E (π s x) ∈ U} := by
  let : CompactSpace (weakOperatorClosure π) := isCompact_iff_compactSpace.mp hπ.1
  obtain ⟨K, _⟩ := exists_groupIdeal_of_admissible hπ
  let g (A : weakOperatorClosure π) : WeakSpace 𝕜 E := toWeakSpace 𝕜 E (closureAction π A x)
  have hg : Continuous g := by
    refine WeakBilin.continuous_of_continuous_eval _ fun l ↦ ?_
    exact (ContinuousLinearMapWOT.continuous_dual_apply x l).comp continuous_subtype_val
  have hAbsorb (h : g K.identity = 0) (a : weakOperatorClosure π) (ha : a ∈ K.carrier) :
      g a = 0 := by
    have hx : closureAction π K.identity x = 0 :=
      (toWeakSpace 𝕜 E).injective <| by simpa [g] using h
    rw [← K.mul_identity ha]
    simp [g, map_mul, hx]
  have hReturn := K.eval_identity_eq_iff_thicklySyndetic continuous_const_mul continuous_mul_const
    (closureInclusion π) (denseRange_closureInclusion π)
    g hg 0 hAbsorb
  rw [K.stable_iff_projection_eq_zero (closureAction π) x]
  have hZero : K.projection (closureAction π) x = 0 ↔ g K.identity = 0 := by
    change closureAction π K.identity x = 0 ↔ toWeakSpace 𝕜 E (closureAction π K.identity x) = 0
    rw [← (toWeakSpace 𝕜 E).map_zero, (toWeakSpace 𝕜 E).injective.eq_iff]
  rw [hZero, hReturn]
  rfl

end WeakOperator

end Mixing.JdLGBridge
end
