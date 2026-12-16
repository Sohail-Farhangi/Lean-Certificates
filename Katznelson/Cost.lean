module
public import Katznelson.Extreme
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A substitute for the appeal to ergodic decomposition in Proposition 14.2.
For a countable family of open tests, the cost is lower semicontinuous
and affine with values in the extended nonnegative reals. A finite minimum
has a compact, restriction-stable set of minimizers. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

def testWeight (j : ℕ) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ j

theorem weight_pos (j : ℕ) : 0 < testWeight j := by
  unfold testWeight
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_pos.mpr (by norm_num : (2:ℝ≥0∞) ≠ ∞)).ne')

theorem weight_ne_top (j : ℕ) : testWeight j ≠ ∞ := by
  unfold testWeight
  finiteness

variable {X : Type} [MeasurableSpace X]

def cost (E : ℕ → ℕ → Set X) (μ : ProbabilityMeasure X) : ℝ≥0∞ :=
  ∑' j : ℕ, testWeight j * ∑' i : ℕ, (μ : Measure X) (E j i)

theorem restriction_identity (μ : ProbabilityMeasure X) {A : Set X}
    (ha : MeasurableSet A) (hp : (μ : Measure X) A ≠ 0)
    (hp' : (μ : Measure X) Aᶜ ≠ 0) :
    (μ : Measure X) = (μ : Measure X) A • (restrictedLaw μ A hp : Measure X) +
      (μ : Measure X) Aᶜ • (restrictedLaw μ Aᶜ hp' : Measure X) := by
  change _ = _ • (_⁻¹ • (μ : Measure X).restrict A) +
    _ • (_⁻¹ • (μ : Measure X).restrict Aᶜ)
  rw [smul_smul,smul_smul,ENNReal.mul_inv_cancel hp (measure_ne_top _ _),
    ENNReal.mul_inv_cancel hp' (measure_ne_top _ _),one_smul,one_smul,
    Measure.restrict_add_restrict_compl ha]

theorem cost_affine (E : ℕ → ℕ → Set X) {μ ν ρ : ProbabilityMeasure X}
    {a b : ℝ≥0∞} (h : (μ : Measure X) = a • (ν : Measure X) + b • (ρ : Measure X)) :
    cost E μ = a * cost E ν + b * cost E ρ := by
  unfold cost
  simp only [h,Measure.add_apply, Measure.smul_apply,smul_eq_mul, ENNReal.tsum_add,
    ENNReal.tsum_mul_left, mul_add]
  simp only [mul_left_comm (testWeight _) a, mul_left_comm (testWeight _) b,
    ENNReal.tsum_mul_left]

theorem cost_left {w u v a b : ℝ≥0∞} (he : w = a*u + b*v)
    (ha : a ≠ 0) (hs : a+b = 1) (hw : w ≠ ∞) (hv : w ≤ v) : u ≤ w := by
  have ha' : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans le_self_add hs.le)
  have hb' : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans le_add_self hs.le)
  by_contra! hu
  have hlt : w < w := calc
    w = a*w + b*w := by rw [← add_mul,hs,one_mul]
    _ < a*u + b*w := ENNReal.add_lt_add_right (ENNReal.mul_ne_top hb' hw)
      (ENNReal.mul_lt_mul_right ha ha' hu)
    _ ≤ a*u + b*v := add_le_add_right (mul_le_mul_right hv b) _
    _ = w := he.symm
  exact lt_irrefl _ hlt

theorem finite_cost {E : ℕ → ℕ → Set X} {μ : ProbabilityMeasure X} {η : ℕ → ℝ≥0∞}
    (hη : ∑' i, η i ≠ ∞) (h : ∀ j i, (μ : Measure X) (E j i) ≤ η i) :
    cost E μ ≠ ∞ := by
  have hle : cost E μ ≤ (∑' j : ℕ, testWeight j) * ∑' i, η i := by
    rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun j => mul_le_mul_right (ENNReal.tsum_le_tsum (h j)) _
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (by unfold testWeight; rw [ENNReal.tsum_geometric_two]; norm_num) hη) hle

theorem cost_tendsto {E : ℕ → ℕ → Set X} {μ : ProbabilityMeasure X} (h : cost E μ ≠ ∞)
    (j : ℕ) : Tendsto (fun i => (μ : Measure X) (E j i)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_atTop_zero_of_tsum_ne_top
  have hf := ne_top_of_le_ne_top h (ENNReal.le_tsum
    (f := fun j => testWeight j * ∑' i, (μ : Measure X) (E j i)) j)
  intro he
  apply hf
  rw [he, ENNReal.mul_top (weight_pos j).ne']

variable [TopologicalSpace X] [MetrizableSpace X] [BorelSpace X]

theorem law_lsc {U : Set X} (hu : IsOpen U) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X => (μ : Measure X) U) :=
  lowerSemicontinuous_iff_le_liminf.mpr fun x =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (μs := id) (μ := x) tendsto_id hu

theorem cost_lsc {E : ℕ → ℕ → Set X} (h : ∀ j i, IsOpen (E j i)) :
    LowerSemicontinuous (cost E) := by
  apply lowerSemicontinuous_tsum
  intro j
  exact (ENNReal.continuous_const_mul (weight_ne_top j)).comp_lowerSemicontinuous
    (lowerSemicontinuous_tsum fun i => law_lsc (h j i)) (fun _ _ h' => mul_le_mul_right h' _)

theorem System.ergodic_tests [CompactSpace X] {T : System X}
    {E : ℕ → ℕ → Set X} (ho : ∀ j i, IsOpen (E j i))
    {η : ℕ → ℝ≥0∞} (hη : ∑' i, η i ≠ ∞) {ρ : ProbabilityMeasure X}
    (hi : T.InvariantLaw ρ) (h : ∀ j i, (ρ : Measure X) (E j i) ≤ η i) :
    ∃ μ, T.ErgodicLaw μ ∧ ∀ j, Tendsto (fun i => (μ : Measure X) (E j i)) atTop (𝓝 0) := by
  let K := {μ | T.InvariantLaw μ}
  have hK : IsCompact K := T.law_closed.isCompact
  have hC := cost_lsc ho
  obtain ⟨ν,hν,hmin⟩ := (hC.lowerSemicontinuousOn K).exists_isMinOn ⟨ρ,hi⟩ hK
  have hm := isMinOn_iff.mp hmin
  have hn := ne_top_of_le_ne_top (finite_cost hη h) (hm ρ hi)
  let F := K ∩ cost E ⁻¹' Iic (cost E ν)
  have hc : IsCompact F := hK.inter_right (hC.isClosed_preimage _)
  have hf : F.Nonempty := ⟨ν,hν,le_refl (cost E ν)⟩
  suffices hr : ∀ μ ∈ F, ∀ A : Set X, ∀ hp : (μ : Measure X) A ≠ 0, MeasurableSet A →
      (∀ j, (T j) ⁻¹' A =ᵐ[(μ : Measure X)] A) → restrictedLaw μ A hp ∈ F by
    obtain ⟨μ,hμ,he⟩ := T.select_ergodic F hc hf (fun _ h' => h'.1) hr
    exact ⟨μ,he,cost_tendsto (ne_top_of_le_ne_top hn (show cost E μ ≤ cost E ν from hμ.2))⟩
  intro μ hμ A hp ha hA
  have hi' : T.InvariantLaw μ := hμ.1
  have hw : cost E μ ≤ cost E ν := hμ.2
  refine ⟨fun j => restrictedLaw_preserving hp ha (hi' j) (hA j),?_⟩
  change cost E (restrictedLaw μ A hp) ≤ cost E ν
  by_cases hc' : (μ : Measure X) Aᶜ = 0
  · have hfull : (μ : Measure X) A = 1 := by
      simpa [hc'] using (measure_add_measure_compl (μ := (μ : Measure X)) ha)
    have he : restrictedLaw μ A hp = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      change ((μ : Measure X) A)⁻¹ • (μ : Measure X).restrict A = _
      rw [hfull,inv_one,one_smul,Measure.restrict_eq_self_of_ae_mem hc']
    rwa [he]
  have hi'' : T.InvariantLaw (restrictedLaw μ Aᶜ hc') :=
    fun j => restrictedLaw_preserving hc' ha.compl (hi' j) (Filter.EventuallyEqSet.compl (hA j))
  exact le_trans (cost_left (cost_affine E (restriction_identity μ ha hp hc')) hp
    ((measure_add_measure_compl ha).trans measure_univ) (ne_top_of_le_ne_top hn hw)
    (hw.trans (hm _ hi''))) hw

end Katznelson
end
