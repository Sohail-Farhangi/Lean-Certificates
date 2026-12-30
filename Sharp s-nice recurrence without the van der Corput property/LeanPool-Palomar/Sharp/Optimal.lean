module

public import Sharp.Circle
public import Sharp.Phases

/-! # Optimality for the circle and strictness below the endpoint -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace Sharp

theorem circle_phases : Phases (fun k : ℤ => charT (-k)) := by
  refine ⟨fun k => (charT_cont _).measurable,fun k => norm_charT _,by simp,?_⟩
  intro g h x
  rw [show -(g-h) = -g - -h by omega, charT_sub]

theorem circle_dom (μ : Measure Torus) [IsProbabilityMeasure μ] :
    Dominates (fun k => (hat μ k).re) (μ.real {0}) :=
  circle_phases.dom (measurableSet_singleton _) (by rintro _ rfl; simp)

theorem vanish_on_cast {R : Set ℕ} {μ : Measure Torus}
    (h : ∀ r ∈ R, hat μ r = 0) :
    ∀ g ∈ times R, (hat μ g).re = 0 := by
  rintro _ ⟨r,hr,rfl⟩
  rw [h r hr,Complex.zero_re]

/-- Theorem 1.3. No symmetry of the measure is assumed. -/
theorem optimal_atom {s : ℝ} (hs : 2 < s) {R : Set ℕ} (hn : Nice R s)
    (μ : Measure Torus) [IsProbabilityMeasure μ] (hz : ∀ r ∈ R, hat μ r = 0) :
    μ.real {0} ≤ beta s :=
  (circle_dom μ).optimal (vanish_on_cast hz) hs hn.integer

/-- Corollary 4.2 in a form applicable to any extremal witness. -/
theorem sharp_exponent {s : ℝ} (hs : 2 < s) {R : Set ℕ}
    (μ : Measure Torus) [IsProbabilityMeasure μ] (hz : ∀ r ∈ R, hat μ r = 0)
    (ha : beta s ≤ μ.real {0}) :
    (∀ t : ℝ, t < s → ¬ Nice R t) ∧ ¬ VdC R := by
  constructor
  · intro t ht hn
    exact (circle_dom μ).obstruct (vanish_on_cast hz) hs ha ht hn.integer
  · intro hv
    exact ((beta_pos hs).trans_le ha).ne' (hv μ inferInstance hz)

end Sharp
