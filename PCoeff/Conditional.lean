module

public import PCoeff.Local

/-! # Past probabilities along narrowing future cylinders -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


theorem integrate_deviation {S : Set X} {f : X → ℝ} {a r : ℝ}
    (h : Integrable f μ) (hb : ∀ x ∈ S, |f x-a| ≤ r) (hs : MeasurableSet S) :
    |(∫ x in S, f x ∂μ) - a * μ.real S| ≤ r * μ.real S := by
  rw [mul_comm a,← smul_eq_mul,← setIntegral_const,← integral_sub h.integrableOn
    (integrable_const _)]
  refine abs_integral_le_integral_abs.trans ?_
  rw [mul_comm r,← smul_eq_mul,← setIntegral_const]
  exact integral_mono_ae (h.integrableOn.sub (integrable_const _)).abs (integrable_const _)
    (ae_restrict_of_forall_mem hs hb)

theorem center_error {v w x y a r : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hx : |x-a*v| ≤ r*v) (hy : |y-a*w| ≤ r*w) :
    |x*w - y*v| ≤ 2*r*v*w := by
  have h₁ := mul_le_mul_of_nonneg_right hx hw
  have h₂ := mul_le_mul_of_nonneg_right hy hv
  conv_lhs at h₁ => rhs; rw [← abs_of_nonneg hw]
  conv_lhs at h₂ => rhs; rw [← abs_of_nonneg hv]
  rw [← abs_mul] at h₁ h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

def Conditional (μ : Measure X) (W : Window ι X) (U : Set X) (l : ℤ)
    (f : X → ℝ) : Prop :=
  Integrable f μ ∧ ∀ {d V}, Cylinder W.letters l d V →
    (∫ x in V, f x ∂μ) = μ.real (U ∩ V)

omit [MeasurableSpace X] in
theorem extend_left {a b c d : ℤ} {U V : Set X}
    (hu : Cylinder W.letters a b U) (hv : Cylinder W.letters c d V)
    (h : a ≤ c) : Cylinder W.letters a (max b d) (V ∩ U) := by
  intro x y he hx
  exact ⟨hv x y (fun i hi hi' ↦ he i (by omega) (by omega)) hx.1,
    hu x y (fun i hi hi' ↦ he i hi (by omega)) hx.2⟩

variable {U : Set X} {l : ℤ} {f : X → ℝ}

theorem Conditional.test (h : Conditional μ W U l f)
    {b d : ℤ} {E V : Set X} {r : ℝ}
    (he : Cylinder W.letters l b E) (hv : Cylinder W.letters (b+1) d V) (hb : l ≤ b+1)
    (hm : ∀ {i j S}, Cylinder W.letters i j S → MeasurableSet S)
    (hn : ∀ x ∈ E, ∀ y ∈ E, |f x-f y| ≤ r) :
    |μ.real (U ∩ V ∩ E) * μ.real E - μ.real (U ∩ E) * μ.real (V ∩ E)| ≤
      2*r * μ.real (V ∩ E) * μ.real E := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · simp
  have ht := extend_left he hv hb
  rw [inter_assoc,← h.2 ht,← h.2 he]
  exact center_error measureReal_nonneg measureReal_nonneg
    (integrate_deviation h.1 (fun _ hx ↦ hn _ hx.2 y hy) (hm ht))
    (integrate_deviation h.1 (fun _ hx ↦ hn _ hx y hy) (hm he))

end Rare
end PMix.Fixed
