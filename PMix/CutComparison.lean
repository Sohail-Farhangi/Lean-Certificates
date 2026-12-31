module

public import PMix.CutTest
public import PMix.CutComplex
public import PMix.OrbitSeparate

/-! # Uniform comparison for complex test functions -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


variable {ρ : Measure (X × X)} [IsFiniteMeasure ρ] [IsFiniteMeasure ν] {ε K : ℝ}

theorem TestBound.complex_test (h : TestBound ρ ν ε K) (hk : 0 ≤ K)
    {f : X → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    diff ρ f ≤ 4*ε + (2*K)*diff ν f := by
  have h₁ := h.real_test (Complex.continuous_re.measurable.comp hf)
    (fun x ↦ (Complex.abs_re_le_norm _).trans (hb x))
  have h₂ := h.real_test (Complex.continuous_im.measurable.comp hf)
    (fun x ↦ (Complex.abs_im_le_norm _).trans (hb x))
  have hu := diff_parts (ν:=ν) hf hb
  refine (diff_parts (ν:=ρ) hf hb).1.trans ((add_le_add h₁ h₂).trans ?_)
  simp only [Function.comp_apply]
  linarith only [mul_le_mul_of_nonneg_left hu.2.1 hk,mul_le_mul_of_nonneg_left hu.2.2 hk]

theorem Separated.compare [IsProbabilityMeasure m] (h : Separated m ν)
    {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ f : X → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
      diff ν f < d → diff (m.prod m) f < ε := by
  obtain ⟨K,hK,hb⟩ := h (ε/8) (by positivity)
  refine ⟨ε/2/(2*K),by positivity,?_⟩
  intro f hf hc hd
  rw [lt_div_iff₀ (by positivity),mul_comm] at hd
  exact (TestBound.complex_test hb hK.le hf hc).trans_lt (by linarith)

end PMix.Twist
