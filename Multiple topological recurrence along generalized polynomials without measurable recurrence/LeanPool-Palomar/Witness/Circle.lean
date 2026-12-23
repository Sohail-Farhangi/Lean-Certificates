module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Ergodic.AddCircle
/-! The circle of circumference one, with its actual Haar probability. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

abbrev C1 := UnitAddCircle
abbrev Square := C1 × C1
abbrev m : Measure C1 := volume
abbrev area := m.prod m

instance circle_probability : IsProbabilityMeasure (volume : Measure C1) :=
  ⟨by rw [AddCircle.measure_univ]; simp⟩

def wrap : ℝ →+ C1 := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

@[fun_prop] theorem continuous_wrap : Continuous wrap := AddCircle.continuous_mk' 1

theorem wrap_one : wrap 1 = 0 := AddCircle.coe_period _

theorem wrap_mul (q : ℕ) (x : ℝ) : wrap (q*x) = q • wrap x := by
  rw [← nsmul_eq_mul,map_nsmul]

theorem wrap_small {t : ℝ} (h : |t| ≤ 1/2) : ‖wrap t‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff 1 (one_ne_zero : (1 : ℝ) ≠ 0)).mpr (by simpa using h)

theorem half_bound (t : C1) : ‖t‖ ≤ 1/2 := by
  simpa using AddCircle.norm_le_half_period 1 (x := t) one_ne_zero

theorem wrap_le (t : ℝ) : ‖wrap t‖ ≤ |t| := by
  rcases le_total |t| (1/2) with ht|ht
  · exact (wrap_small ht).le
  · exact (half_bound _).trans ht

theorem wrap_dist (a b : ℝ) : dist (wrap a) (wrap b) ≤ |a-b| := by
  rw [dist_eq_norm,← map_sub]
  exact wrap_le _

def rep (x : C1) : ℝ := (AddCircle.measurableEquivIco 1 (-(1/2)) x).val

@[fun_prop] theorem measurable_rep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 (-(1/2))).measurable

theorem rep_wrap (x : C1) : wrap (rep x) = x := AddCircle.coe_equivIco (p := (1:ℝ)) (a := -(1/2))

theorem rep_range (x : C1) : -(1/2) ≤ rep x ∧ rep x < 1/2 := by
  have h : -(1/2) ≤ rep x ∧ rep x < -(1/2)+1 :=
    (AddCircle.measurableEquivIco 1 (-(1/2)) x).property
  exact ⟨h.1,by linarith [h.2]⟩

theorem rep_norm (x : C1) : |rep x| = ‖x‖ := by
  have h := wrap_small (abs_le.mpr ⟨(rep_range x).1,(rep_range x).2.le⟩)
  rwa [rep_wrap,eq_comm] at h

def half := wrap (1/2)
theorem half_norm : ‖half‖ = 1/2 := by
  rw [half,wrap_small] <;> norm_num

theorem half_twice : half + half = 0 := by
  rw [half,← map_add,add_halves,wrap_one]

theorem circle_scaling {q : ℕ} (h : 0 < q) : MeasurePreserving (fun x : C1 => q • x) m m := by
  rcases eq_or_lt_of_le (show 1 ≤ q from h) with h|h
  · subst q
    simp only [one_smul]
    exact MeasurePreserving.id m
  · exact (AddCircle.ergodic_nsmul (T := 1) h).1
end Witness.Torus
