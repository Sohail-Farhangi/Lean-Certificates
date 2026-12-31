module

public import PCoeff.IncidenceTail

/-! # Adjoining a radial parameter to a compact normalized set -/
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


def rays (X : Set (Space k)) : Set (Space k) :=
  (fun z : ℝ × Space k ↦ z.1 • z.2) '' (Icc (1:ℝ) 2 ×ˢ X)

theorem mem_rays : y ∈ rays X ↔ ∃ t ∈ Icc (1:ℝ) 2, ∃ x ∈ X, t • x = y := by
  constructor
  · rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact ⟨t,ht,x,hx,rfl⟩
  rintro ⟨t,ht,x,hx,rfl⟩
  exact ⟨(t,x),⟨ht,hx⟩,rfl⟩

theorem rays_compact (h : IsCompact X) : IsCompact (rays X) :=
  (isCompact_Icc.prod h).image (continuous_fst.smul continuous_snd)

def radial : Measure ℝ := volume.restrict (Icc (1:ℝ) 2)
instance : IsProbabilityMeasure radial := by
  constructor
  rw [radial,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

def action (z : ℝ × Space k) := z.1 • z.2
theorem action_meas : Measurable (action (k := k)) :=
  (continuous_fst.smul continuous_snd).measurable

def spread (μ : Measure (Space k)) := (radial.prod μ).map action

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (spread μ) :=
  ⟨by rw [spread,Measure.map_apply action_meas MeasurableSet.univ,Set.preimage_univ,
    measure_univ]⟩

theorem radial_ae : ∀ᵐ t ∂radial, t ∈ Icc (1:ℝ) 2 :=
  ae_restrict_mem measurableSet_Icc

theorem spread_support [IsProbabilityMeasure μ] (h : IsCompact X)
    (hs : ∀ᵐ x ∂μ, x ∈ X) : ∀ᵐ y ∂spread μ, y ∈ rays X := by
  refine (ae_map_iff (p := fun x ↦ x ∈ rays X) action_meas.aemeasurable
    (rays_compact h).measurableSet).mpr ?_
  have hx : ∀ᵐ z ∂radial.prod μ, z ∈ Icc (1:ℝ) 2 ×ˢ X :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod h.measurableSet)).mpr
      (radial_ae.mono fun _ h₁ ↦ hs.mono fun _ h₂ ↦ ⟨h₁,h₂⟩)
  exact hx.mono fun z hz ↦ ⟨z,hz,rfl⟩

end Incidence

end PMix.Fixed
