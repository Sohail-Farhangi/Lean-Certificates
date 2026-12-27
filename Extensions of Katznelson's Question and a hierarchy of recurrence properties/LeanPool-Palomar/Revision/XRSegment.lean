module
public import Katznelson.Extreme

/-! Section 1.2. Two distinct invariant probabilities yield an entire interval of invariant probabilities, which need not be ergodic. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper.Mixtures
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {T : System X}
  {μ ν : ProbabilityMeasure X}

def segment (μ ν : ProbabilityMeasure X) (t : Set.Icc (0:ℝ) 1) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal t.val • (μ:Measure X) + ENNReal.ofReal (1-t.val) • (ν:Measure X), by
    constructor
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
        measure_univ,measure_univ,mul_one,mul_one,← ENNReal.ofReal_add t.property.1
        (sub_nonneg.mpr t.property.2),add_sub_cancel,ENNReal.ofReal_one]⟩

omit [TopologicalSpace X] in
theorem value (μ ν : ProbabilityMeasure X) (t : Set.Icc (0:ℝ) 1) (E : Set X) :
    (segment μ ν t : Measure X).real E =
      t.val * (μ:Measure X).real E + (1-t.val) * (ν:Measure X).real E := by
  change (ENNReal.ofReal t.val * (μ:Measure X) E + ENNReal.ofReal (1-t.val) * (ν:Measure X) E).toReal = _
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal t.property.1, ENNReal.toReal_ofReal
    (sub_nonneg.mpr t.property.2)]
  rfl

theorem invariant (hu : T.InvariantLaw μ) (hv : T.InvariantLaw ν)
    (t : Set.Icc (0:ℝ) 1) : T.InvariantLaw (segment μ ν t) :=
  fun j => ((hu j).smul_measure (ENNReal.ofReal t.val)).add_measure
    ((hv j).smul_measure (ENNReal.ofReal (1-t.val)))

theorem continuum (hu : T.InvariantLaw μ) (hv : T.InvariantLaw ν) (hne : μ ≠ ν) :
    Nonempty (Set.Icc (0:ℝ) 1 ↪ {ρ : ProbabilityMeasure X // T.InvariantLaw ρ}) := by
  obtain ⟨E,hE⟩ : ∃ E : Set X, (μ:Measure X).real E ≠ (ν:Measure X).real E := by
    by_contra! h
    apply hne
    apply Subtype.ext
    apply Measure.ext
    intro s _
    change (μ:Measure X) s = (ν:Measure X) s
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ:Measure X) s)
      (measure_ne_top (ν:Measure X) s)).mp (h s)
  refine ⟨⟨fun t => ⟨segment μ ν t, invariant hu hv t⟩, ?_⟩⟩
  intro t u h
  have he : segment μ ν t = segment μ ν u := congrArg Subtype.val h
  have eq := congrArg (fun ρ : ProbabilityMeasure X => (ρ:Measure X).real E) he
  simp only [value] at eq
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (t.val-u.val)*((μ:Measure X).real E-(ν:Measure X).real E) = 0 by
    linarith)).resolve_right
  exact sub_ne_zero.mpr hE

end Katznelson.Paper.Mixtures
end
