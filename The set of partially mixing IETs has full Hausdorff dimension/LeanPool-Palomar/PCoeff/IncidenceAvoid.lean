module

public import PCoeff.IncidenceSelect
public import Mathlib.MeasureTheory.Measure.Support

/-! # Excluding a proper hyperplane from a cloud -/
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


variable [IsFiniteMeasure μ]

theorem avoid_form (h : Scale D ε R) (hx : Cloud μ X D ε R)
    (hf : f ≠ 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  have he : ∃ v, f v ≠ 0 := by
    by_contra! hm
    apply hf
    ext x
    exact hm x
  obtain ⟨v,hv⟩ := he
  let w := (f v)⁻¹ • v
  have hw : f w = 1 := by simp [w,hv]
  let M := max ‖f‖ ‖w‖
  let E := {x | f x = 0}
  have ht : Tendsto (fun n : ℕ ↦ D * bandCost k R M * shrink^n) atTop (𝓝 0) :=
    tail_zero _
  have hu (n : ℕ) :
      μ.real E ≤ D * bandCost k R M * shrink^n := by
    have hA : shrink^n ∈ Ioc (0:ℝ) 1 :=
      ⟨pow_pos shrink_pos _,pow_le_one₀ shrink_pos.le shrink_lt.le⟩
    have ha := hA.1
    have hb := h.bound
    have hB := hx.grow.at_power h.bound hA (n := 2) (by norm_num; linarith [h.small,h.defect])
    have hh := hB.one (by positivity) ⟨pow_pos ha 2,pow_le_one₀ ha.le hA.2⟩
      le_rfl h.radius (le_max_left ‖f‖ ‖w‖) hw (le_max_right _ ‖w‖)
    have hm : μ E ≤ μ (box R f ((shrink^n)^2)) := by
      apply measure_mono_ae
      filter_upwards [hx.bounded] with x h₁ he
      refine ⟨h₁,?_⟩
      change f x = 0 at he
      change |f x| ≤ _
      rw [he,abs_zero]
      positivity
    refine (ENNReal.toReal_mono (measure_ne_top μ _) hm).trans (hh.trans_eq ?_)
    dsimp [M]
    field_simp
  have hn : μ.real E = 0 := le_antisymm
    (ge_of_tendsto ht (Eventually.of_forall hu)) measureReal_nonneg
  have hn' := (ENNReal.toReal_eq_zero_iff (μ E)).mp hn
  rw [ae_iff]
  simpa [E] using hn'.resolve_right (measure_ne_top μ _)

end Incidence

end PMix.Fixed
