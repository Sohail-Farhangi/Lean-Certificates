module

public import PMix.HullGap
public import PMix.HullPull

/-! # Pointwise limits along an energy-minimizing sequence -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


namespace Hull

variable {I : Type*} {S : I → X → X} {W : I → X → ℂ} {u f g : X → ℂ}


variable [IsProbabilityMeasure m] {F G : ℕ → X → ℂ}

theorem summable_gap (a : Admissible m S W u) (h : ∀ n, Near m S W u n (F n))
    (k : ∀ n, Near m S W u n (G n)) :
    ∀ᵐ x ∂m, Summable (fun n ↦ ‖F n x - G n x‖) := by
  refine summable_ae (F := fun n x ↦ ‖F n x - G n x‖)
    (fun n ↦ (((h n).avg.integrable a).sub ((k n).avg.integrable a)).norm)
    (fun _ _ ↦ norm_nonneg _) ?_
  exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun n ↦ (h n).gap a (k n))
    ((summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left 3)

def point (F : ℕ → X → ℂ) (x : X) : ℂ :=
  ⟨limsup (fun n ↦ (F n x).re) atTop,limsup (fun n ↦ (F n x).im) atTop⟩

theorem mpoint (h : ∀ n, Measurable (F n)) : Measurable (point F) := by
  have h₁ := Measurable.limsup fun n ↦ Complex.continuous_re.measurable.comp (h n)
  have h₂ := Measurable.limsup fun n ↦ Complex.continuous_im.measurable.comp (h n)
  have hc : Continuous (fun z : ℝ × ℝ ↦ Complex.mk z.1 z.2) := by
    have he : (fun z : ℝ × ℝ ↦ Complex.mk z.1 z.2) =
        fun z ↦ (z.1:ℂ) + z.2*Complex.I := by
      funext z
      apply Complex.ext <;> simp
    rw [he]
    fun_prop
  exact hc.measurable.comp (h₁.prodMk h₂)

theorem limit_point (a : Admissible m S W u) (h : ∀ n, Near m S W u n (F n)) :
    ∀ᵐ x ∂m, Tendsto (fun n ↦ F n x) atTop (𝓝 (point F x)) := by
  filter_upwards [summable_gap a h (G:=fun n ↦ F (n+1)) (fun n ↦ (h _).prev)] with x hx
  have hc : CauchySeq (fun n ↦ F n x) :=
    cauchySeq_of_summable_dist (by simpa only [dist_eq_norm] using hx)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  have he : point F x = y := Complex.ext
    ((Complex.continuous_re.tendsto y).comp hy).limsup_eq
    ((Complex.continuous_im.tendsto y).comp hy).limsup_eq
  rwa [he]

end Hull
end PMix.Twist
