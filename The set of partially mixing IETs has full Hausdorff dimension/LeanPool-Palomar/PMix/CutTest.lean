module

public import PMix.CutIntegral

/-! # Uniform comparison for real tests by integration over cuts -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


variable {ρ : Measure (X × X)} [IsFiniteMeasure ρ] [IsFiniteMeasure ν] {ε K : ℝ}

def TestBound (ρ ν : Measure (X × X)) (ε K : ℝ) :=
  ∀ E : Set X, MeasurableSet E → ρ.real (boundary E) ≤ ε + K*ν.real (boundary E)

theorem TestBound.real_test (h : TestBound ρ ν ε K) {f : X → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) :
    (∫ p, |f p.1 - f p.2| ∂ρ) ≤ 2*ε + K*∫ p, |f p.1 - f p.2| ∂ν := by
  obtain ⟨hi,he⟩ := cross_sum (ν:=ρ) hf hb
  obtain ⟨hj,hd⟩ := cross_sum (ν:=ν) hf hb
  have hh : (∫ t, ρ.real (crossBelow f t) ∂axis) ≤
      ∫ t, ε + K*ν.real (crossBelow f t) ∂axis := by
    refine integral_mono hi ((integrable_const _).add (hj.const_mul K)) ?_
    exact fun t ↦ h _ (measurableSet_le hf measurable_const)
  rwa [integral_add (integrable_const _) (hj.const_mul K),integral_const,axis_size,
    smul_eq_mul,integral_const_mul,he,hd] at hh

end PMix.Twist
