module

public import PCoeff.IncidenceFiber

/-! # Uniform control of a bad rectangle including fine tails -/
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

variable {P G H : Kernel k} {δ : ℝ}


variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

set_option maxHeartbeats 600000 in
theorem coarse (h : Scale D ε R) (hY : Cloud ν Y D ε R)
    (hg : ∀ᵐ y ∂ν, y ∈ band g t)
    (hr : r ∈ Ioc (0:ℝ) 1) (ht : r ≤ t) (hc : ∀ᵐ x ∂μ, Cross (B x) g M) :
    mass μ ν B r ≤ μ.real univ * (D*r^(-ε)*doubleCost k R M*t) := by
  have hi := sample_int (μ:=μ) (ν:=ν) B hr.1
  rw [mass,integral_prod _ hi]
  have hd := h.bound
  have hr' := hr.1
  refine (integral_mono_ae hi.integral_prod_left
    (integrable_const (D*r^(-ε)*doubleCost k R M*t)) ?_).trans_eq ?_
  · filter_upwards [hc] with x hx
    change (∫ y, tent r (B x y) ∂ν) ≤ D*r^(-ε)*doubleCost k R M*t
    exact fiber (f:=B x) (g:=g) (M:=M) (t:=t) (hY.grow _ hr.1 hr.2) (hY.bounded.and hg) hr ht (by positivity) h.radius hx
  rw [integral_const,smul_eq_mul]

theorem rect (h : Scale D ε R) (hX : Cloud μ X D ε R) (hY : Cloud ν Y D ε R)
    (hb : Active B X L) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hg : F ⊆ band g t) (ht : width n ≤ t) (hn : n ≤ m)
    (hc : ∀ x ∈ X ∩ E, Cross (B x) g M) :
    mass (μ.restrict E) (ν.restrict F) B (width m) ≤
      μ.real E * (D*(width n)^(-ε)*doubleCost k R M*t) + tailCost k D R L * shrink^n := by
  have h₁ := hX.smaller (Measure.restrict_le_self (s:=E))
  have h₂ := hY.smaller (Measure.restrict_le_self (s:=F))
  have hh := coarse (μ:=μ.restrict E) (B:=B) (M:=M) h h₂
    ((ae_restrict_mem hF).mono fun _ hi ↦ hg hi) ⟨width_pos n,width_le n⟩ ht
    ((h₁.support.and (ae_restrict_mem hE)).mono fun _ hi ↦ hc _ hi)
  rw [measureReal_def,Measure.restrict_apply_univ] at hh
  have he := (abs_le.mp (h.tail h₁ h₂ hb hn)).1
  rw [measureReal_def]
  linarith only [hh,he]

end Incidence

end PMix.Fixed
