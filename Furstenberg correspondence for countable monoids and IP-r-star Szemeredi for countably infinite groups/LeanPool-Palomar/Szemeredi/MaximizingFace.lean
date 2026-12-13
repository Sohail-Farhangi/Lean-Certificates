module
public import Szemeredi.Correspondence

/-! # The compact face of maximizing invariant laws -/
@[expose] public section
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
namespace Szemeredi

variable {S : Type*} [Monoid S] {B : Set S}

namespace Laws

def blend (μ ν : ProbabilityMeasure (hull B)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 1) : ProbabilityMeasure (hull B) :=
  ⟨ENNReal.ofReal a • (μ : Measure (hull B)) + ENNReal.ofReal b • (ν : Measure (hull B)),
    ⟨by rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
      smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add ha hb, h, ENNReal.ofReal_one]⟩⟩

def value (μ : ProbabilityMeasure (hull B)) := (μ : Measure (hull B)).real (hit B)

def maximizers (B : Set S) : Set (ProbabilityMeasure (hull B)) :=
  {μ | Invariant μ ∧ value μ = dmp B}

variable {μ ν : ProbabilityMeasure (hull B)} {a b : ℝ}

theorem affine (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    value (blend μ ν ha hb h) = a * value μ + b * value ν := by
  simp only [value, blend, measureReal_def, ProbabilityMeasure.coe_mk, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

theorem convex_invariant (hm : Invariant μ) (hn : Invariant ν)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    Invariant (blend μ ν ha hb h) := by
  intro s
  have f := (hm s).measurable
  refine ⟨f,?_⟩
  simp only [blend, ProbabilityMeasure.coe_mk, Measure.map_add _ _ f,
    Measure.map_smul _ f.aemeasurable, (hm s).map_eq, (hn s).map_eq]

theorem convex_maximizers (hm : μ ∈ maximizers B) (hn : ν ∈ maximizers B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    blend μ ν ha hb h ∈ maximizers B := by
  refine ⟨convex_invariant hm.1 hn.1 ha hb h,?_⟩
  rw [affine, hm.2, hn.2, ← add_mul, h, one_mul]

variable [Countable S]

theorem continuous_value (B : Set S) : Continuous (value (B := B)) := by
  have h := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.indicator (hit B) (hit_clopen B))
  exact h.congr fun _ => integral_indicator_one (hit_clopen B).isClosed.measurableSet

theorem compact_face (B : Set S) :
    IsCompact {μ : ProbabilityMeasure (hull B) | Invariant μ} ∧
    (maximizers B).Nonempty ∧ IsCompact (maximizers B) ∧
    ∀ (μ ν : ProbabilityMeasure (hull B)), Invariant μ → Invariant ν →
      ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a+b = 1),
        blend μ ν ha.le hb.le h ∈ maximizers B → μ ∈ maximizers B ∧ ν ∈ maximizers B := by
  obtain ⟨ρ,hi,hm,_⟩ := attaining B
  have hc : IsClosed {μ : ProbabilityMeasure (hull B) | Invariant μ} :=
    invariant_laws_closed (shift B) (continuous_shift B)
  refine ⟨hc.isCompact,⟨ρ,hi,hm⟩,(hc.inter (isClosed_eq (continuous_value B)
    (continuous_const (y := dmp B)))).isCompact,?_⟩
  intro μ ν hμ hν a b ha hb h hmax
  have he := hmax.2
  rw [affine] at he
  have he' : a * dmp B + b * dmp B = dmp B := by rw [← add_mul, h, one_mul]
  have hu : value μ ≤ dmp B := le_dmp μ hμ
  have hv : value ν ≤ dmp B := le_dmp ν hν
  refine ⟨⟨hμ, hu.antisymm (le_of_not_gt fun hl => ?_)⟩,
    hν, hv.antisymm (le_of_not_gt fun hl => ?_)⟩
  · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hl ha)
      (mul_le_mul_of_nonneg_left hv hb.le)).ne (he.trans he'.symm)
  exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu ha.le)
    (mul_lt_mul_of_pos_left hl hb)).ne (he.trans he'.symm)

end Laws
end Szemeredi
