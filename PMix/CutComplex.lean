module

public import PMix.OrbitDrift

/-! # Disagreement and oscillation for bounded complex functions -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


variable {f : X → ℂ}

def diff (ν : Measure (X × X)) (f : X → ℂ) := ∫ p, ‖f p.1 - f p.2‖ ∂ν

theorem test_int [IsFiniteMeasure m] (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable f m :=
  (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (.of_forall hb)

theorem delta_int [IsFiniteMeasure ν] (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun p ↦ f p.1 - f p.2) ν :=
  (test_int (hf.comp measurable_fst) (fun x ↦ hb x.1)).sub
    (test_int (hf.comp measurable_snd) (fun x ↦ hb x.2))

theorem diff_nonneg (ν : Measure (X × X)) (f : X → ℂ) : 0 ≤ diff ν f :=
  integral_nonneg (fun _ ↦ norm_nonneg _)

theorem diff_parts [IsFiniteMeasure ν] (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    diff ν f ≤ (∫ p, |(f p.1).re - (f p.2).re| ∂ν) +
      (∫ p, |(f p.1).im - (f p.2).im| ∂ν) ∧
    (∫ p, |(f p.1).re - (f p.2).re| ∂ν) ≤ diff ν f ∧
    (∫ p, |(f p.1).im - (f p.2).im| ∂ν) ≤ diff ν f := by
  have hi := delta_int (ν:=ν) hf hb
  have hr : Integrable (fun p ↦ |(f p.1).re - (f p.2).re|) ν := hi.re.abs
  have hm : Integrable (fun p ↦ |(f p.1).im - (f p.2).im|) ν := hi.im.abs
  refine ⟨?_,integral_mono hr hi.norm (fun p ↦ Complex.abs_re_le_norm (f p.1 - f p.2)),
    integral_mono hm hi.norm (fun p ↦ Complex.abs_im_le_norm (f p.1 - f p.2))⟩
  rw [← integral_add hr hm]
  exact integral_mono hi.norm (hr.add hm)
    (fun p ↦ Complex.norm_le_abs_re_add_abs_im (f p.1 - f p.2))

end PMix.Twist
