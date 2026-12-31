module

public import PCoeff.IncidenceSignal

/-! # Restricted measures on compact parameter sets -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}


structure Cloud (μ : Measure (Space k)) (X : Set (Space k)) (D ε R : ℝ) : Prop where
  compact : IsCompact X
  support : ∀ᵐ x ∂μ, x ∈ X
  bound : X ⊆ closedBall 0 R
  grow : Growth μ ε D
  mass : μ.real univ ≤ 1

theorem Cloud.smaller [IsFiniteMeasure μ] (h : Cloud μ X D ε R) (hν : ν ≤ μ) :
    Cloud ν X D ε R :=
  ⟨h.compact,ae_mono hν h.support,h.bound,
    fun r hr hr' ↦ (h.grow r hr hr').smaller hν,
    (ENNReal.toReal_mono (measure_ne_top μ _) (hν univ)).trans h.mass⟩

theorem Cloud.bounded (h : Cloud μ X D ε R) : ∀ᵐ x ∂μ, x ∈ closedBall 0 R :=
  h.support.mono (fun _ hx ↦ h.bound hx)

def sample (B : Kernel k) (r : ℝ) (z : Space k × Space k) := tent r (B z.1 z.2)

theorem sample_cont (B : Kernel k) (r : ℝ) : Continuous (sample B r) :=
  (continuous_tent r).comp ((B.continuous.comp continuous_fst).clm_apply continuous_snd)

theorem sample_int [IsFiniteMeasure μ] [IsFiniteMeasure ν] (B : Kernel k) (hr : 0 < r) :
    Integrable (sample B r) (μ.prod ν) := by
  apply Integrable.of_bound (sample_cont _ _).aestronglyMeasurable (1/r)
  filter_upwards with z
  rw [Real.norm_eq_abs,sample,abs_of_nonneg (tent_nn _ _)]
  exact tent_bound hr _

def mass (μ ν : Measure (Space k)) (B : Kernel k) (r : ℝ) :=
  ∫ z, sample B r z ∂μ.prod ν

theorem mass_nn (μ ν : Measure (Space k)) (B : Kernel k) (r : ℝ) :
    0 ≤ mass μ ν B r := integral_nonneg (fun _ ↦ tent_nn _ _)

theorem mass_step [IsFiniteMeasure μ] [IsFiniteMeasure ν] (B : Kernel k) (hr : 0 < r) :
    mass μ ν B r - mass μ ν B (r/2) = ∫ y, signal B μ r y ∂ν := by
  have hi : Integrable (fun z ↦ sample B r z - sample B (r/2) z) (μ.prod ν) :=
    (sample_int _ hr).sub (sample_int _ (half_pos hr))
  rw [mass,mass,← integral_sub (sample_int _ hr) (sample_int _ (half_pos hr)),
    integral_prod_symm _ hi]
  rfl

end Incidence

end PMix.Fixed
