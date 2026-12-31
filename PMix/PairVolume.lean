module

public import PMix.GridEstimate
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Integrating over the held coordinate -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window MeasureTheory Filter Real Set
open scoped Classical Topology
namespace PMix.Cascade

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {R : ℝ}

theorem section_bound {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (h : ∀ y, ν.real {x | (x,y) ∈ E} ≤ R) :
    (ν.prod ν).real E ≤ R * ν.real univ := by
  have h₀ := (measureReal_nonneg.trans (h 0))
  have hm : (ν.prod ν) E ≤ ENNReal.ofReal R * ν univ := by
    rw [Measure.prod_apply_symm hE,← lintegral_const]
    apply lintegral_mono
    intro y
    exact (ofReal_measureReal (μ:=ν) (s:={x | (x,y) ∈ E})).symm.le.trans
      (ENNReal.ofReal_le_ofReal (h y))
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal h₀] using
    ENNReal.toReal_mono (by finiteness) hm

variable {k : ℕ} {H : ℕ → Row k} {η ρ : ℝ} {N m : ℕ}

def paired (H : ℕ → Row k) (η ρ : ℝ) (N m : ℕ) :=
    {z : ℝ × ℝ | Slice H η ρ N m z.1 z.2 ∨ Slice H η ρ N m z.2 z.1}

theorem pair_bound (h : ∀ y, ν.real {x | Slice H η ρ N m x y} ≤ R) :
    (ν.prod ν).real (paired H η ρ N m) ≤ 2 * (R * ν.real univ) := by
  let E := {z : ℝ × ℝ | Slice H η ρ N m z.1 z.2}
  have hm : MeasurableSet E := measurable_slice measurable_fst measurable_snd _ _ _ _ _
  have he : (ν.prod ν).real (Prod.swap ⁻¹' E) = (ν.prod ν).real E := by
    rw [measureReal_def,← Measure.map_apply measurable_swap hm,Measure.prod_swap]
    rfl
  refine (measureReal_union_le E (Prod.swap ⁻¹' E)).trans ?_
  rw [he,← two_mul]
  exact mul_le_mul_of_nonneg_left (section_bound hm h) (by norm_num)

end PMix.Cascade
