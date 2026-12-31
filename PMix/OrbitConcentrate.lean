module

public import PMix.OrbitOuter

/-! # A unit observable of small uniform variation concentrates in mean -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


variable [IsProbabilityMeasure m] {f : X → ℂ}

theorem mean_bound (hf : Measurable f) (hb : ∀ x, ‖f x‖ = 1)
    {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : ‖c‖ = 1) :
    (∫ x, ‖f x-c‖ ∂m) ≤ 2*r + m.real {x | 2*r ≤ ‖f x-c‖} * 2 := by
  let E := {x | 2*r ≤ ‖f x-c‖}
  have hE : MeasurableSet E := measurableSet_le measurable_const (hf.sub measurable_const).norm
  have hi : Integrable (fun x ↦ ‖f x-c‖) m :=
    ((test_int hf (fun x ↦ (hb x).le)).sub (integrable_const _)).norm
  have hu : Integrable (E.indicator (fun _ ↦ (2:ℝ))) m :=
    (integrable_const _).indicator hE
  have hv : (∫ x, ‖f x-c‖ ∂m) ≤ ∫ x, 2*r + E.indicator (fun _ ↦ (2:ℝ)) x ∂m := by
    apply integral_mono hi ((integrable_const _).add hu)
    intro x
    by_cases h : x ∈ E
    · rw [Pi.add_apply,indicator_of_mem h]
      linarith only [norm_sub_le (f x) c,hb x,hc,hr]
    rw [Pi.add_apply,indicator_of_notMem h,add_zero]
    exact le_of_not_ge h
  rwa [integral_add (integrable_const _) hu,integral_const,probReal_univ,one_smul,
    integral_indicator hE,setIntegral_const,smul_eq_mul] at hv

theorem nearly_constant (hm : ∀ t, MeasurePreserving (T.move t) m m)
    (he : ErgodicLaw (fun t ↦ ⇑(T.move t)) m) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ f : X → ℂ, Measurable f → (∀ x, ‖f x‖ = 1) →
      (∀ t, variation m T f t ≤ d) → ∃ c : ℂ, ‖c‖ = 1 ∧ (∫ x, ‖f x-c‖ ∂m) < ε := by
  let r := ε/8
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨a,ha,h⟩ := heavy_phase (m:=m) hr
  refine ⟨a*r*r,by positivity,?_⟩
  intro f hf hb hu
  obtain ⟨c,hc,h₀⟩ := h f hb
  have ht := outside_bound hm he hf hb hr hu c
  rw [mul_div_cancel_right₀ _ hr.ne'] at ht
  have hl := le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right h₀ measureReal_nonneg).trans ht) ha
  exact ⟨c,hc,(mean_bound hf hb hr hc).trans_lt (by unfold r at *; linarith)⟩

end PMix.Twist
