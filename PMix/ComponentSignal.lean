module

public import PMix.ComponentLimit

/-! # The invariant signal attached to a test event -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}


def sequence (μ : Measure X) (T : I → X → X) (A : Set X) (n : ℕ) :=
  (approx μ T A n).choose

theorem near_seq (μ : Measure X) (T : I → X → X) (A : Set X) (n : ℕ) :
    Near μ T A n (sequence μ T A n) :=
  (approx μ T A n).choose_spec

def signal (μ : Measure X) (T : I → X → X) (A : Set X) (x : X) :=
  limsup (fun n ↦ sequence μ T A n x) atTop

theorem measurable_signal (μ : Measure X) (hm : ∀ i, Measurable (T i))
    (ha : MeasurableSet A) : Measurable (signal μ T A) :=
  Measurable.limsup fun n ↦ (near_seq μ T A n).avg.meas hm ha

variable [IsProbabilityMeasure μ]

theorem signal_ae (hm : ∀ i, Measurable (T i)) (ha : MeasurableSet A) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ sequence μ T A n x) atTop (𝓝 (signal μ T A x)) :=
  near_limit (near_seq μ T A) hm ha

theorem signal_invariant (hm : ∀ i, MeasurePreserving (T i) μ μ) (ha : MeasurableSet A)
    (i : I) : signal μ T A ∘ T i =ᵐ[μ] signal μ T A := by
  have ht j := (hm j).measurable
  have h := signal_ae (μ := μ) ht ha
  have hs := near_summable (G := fun n ↦ sequence μ T A n)
    (F := fun n ↦ sequence μ T A n ∘ T i)
    (fun n ↦ (near_seq μ T A n).pull hm ha i) (near_seq μ T A) ht ha
  filter_upwards [h,(hm i).quasiMeasurePreserving.ae h,hs] with x hx hy hz
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique (hy.sub hx).abs hz.tendsto_atTop_zero))

end PMix.Components
