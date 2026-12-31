module

public import PMix.OrbitSphere

/-! # Concentration under uniform near-invariance in an ergodic flow -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


variable [IsProbabilityMeasure m] {f : X → ℂ}

def variation (m : Measure X) (T : Motion X) (f : X → ℂ) (t : ℝ) :=
  ∫ x, ‖f (T.move t x) - f x‖ ∂m

theorem outside_bound (hm : ∀ t, MeasurePreserving (T.move t) m m)
    (he : ErgodicLaw (fun t ↦ ⇑(T.move t)) m) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ = 1) {r d : ℝ} (hr : 0 < r)
    (hu : ∀ t, variation m T f t ≤ d) (c : ℂ) :
    m.real {x | ‖f x - c‖ < r} * m.real {x | 2*r ≤ ‖f x-c‖} ≤ d/r := by
  have ha (u v : ℝ) : T.move u ∘ T.move v = T.move (u+v) := by
    ext x
    rw [Function.comp_apply,← T.add,add_comm]
  have hi := (hf.sub (measurable_const (a:=c))).norm
  refine he.overlap hm (measurableSet_le measurable_const hi) ha (funext T.zero) ?_
  intro t
  let B := T.move t ⁻¹' {x | 2*r ≤ ‖f x-c‖} ∩ {x | ‖f x-c‖ < r}
  have hB : MeasurableSet B :=
    ((measurableSet_le measurable_const hi).preimage (hm t).measurable).inter
      (measurableSet_lt hi measurable_const)
  have hu' := test_int (m:=m) hf (fun x ↦ (hb x).le)
  have hs : Integrable (fun x ↦ ‖f (T.move t x)-f x‖) m :=
    ((test_int (hf.comp (hm t).measurable) (fun x ↦ (hb _).le)).sub hu').norm
  have h : (∫ x, B.indicator (fun _ ↦ r) x ∂m) ≤ variation m T f t := by
    refine integral_mono ((integrable_const _).indicator hB) hs ?_
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have h₁ : 2*r ≤ ‖f (T.move t x)-c‖ := hx.1
      have h₂ : ‖f x-c‖ < r := hx.2
      linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub (f (T.move t x)) (f x) c]
    rw [indicator_of_notMem hx]
    exact norm_nonneg _
  rw [integral_indicator hB,setIntegral_const,smul_eq_mul] at h
  exact (le_div_iff₀ hr).mpr (h.trans (hu t))

end PMix.Twist
