module

public import PMix.HullFixed

/-! # If invariant functions vanish, finite averages have small absolute mean -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


namespace Hull

variable {I : Type*} {S : I → X → X} {W : I → X → ℂ} {u f g : X → ℂ}


variable [IsProbabilityMeasure m]

def Fixed (m : Measure X) (S : I → X → X) (W : I → X → ℂ) (f : X → ℂ) :=
  ∀ i, act S W i f =ᵐ[m] f

theorem small_or_fixed (a : Admissible m S W u)
    (h : ∀ g : X → ℂ, Measurable g → Fixed m S W g → (∀ᵐ x ∂m, g x = 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ f, Blend S W u f ∧ (∫ x, ‖f x‖ ∂m) < ε := by
  obtain ⟨F,hF,hm,ht,hi⟩ := projection a
  have hc : ∀ᵐ x ∂m, Tendsto (fun n ↦ ‖F n x‖) atTop (𝓝 0) := by
    filter_upwards [ht,h (point F) hm hi] with x hx hz
    simpa only [hz,norm_zero] using hx.norm
  have hl := tendsto_integral_of_dominated_convergence (F:=fun n x ↦ ‖F n x‖)
    (f:=fun _ ↦ (0:ℝ)) (fun _ ↦ (1:ℝ)) (fun n ↦ (hF n).integrable a |>.norm.aestronglyMeasurable)
    (integrable_const _) (fun n ↦ .of_forall fun x ↦ by
      rw [norm_norm]; exact (hF n).bounds a x) hc
  rw [integral_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds he)).exists
  exact ⟨F n,hF n,hn⟩

end Hull
end PMix.Twist
