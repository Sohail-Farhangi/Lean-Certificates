module

public import PMix.GaugePower
public import PMix.ComponentLimit

/-! # Finite twisted averages with an arbitrary seed -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


namespace Hull

variable {I : Type*} {S : I → X → X} {W : I → X → ℂ} {u f g : X → ℂ}


def act (S : I → X → X) (W : I → X → ℂ) (i : I) (f : X → ℂ) (x : X) :=
  W i x * f (S i x)

inductive Blend (S : I → X → X) (W : I → X → ℂ) (u : X → ℂ) : (X → ℂ) → Prop
  | seed : Blend S W u u
  | pull {f : X → ℂ} : Blend S W u f → ∀ i, Blend S W u (act S W i f)
  | half {f g : X → ℂ} : Blend S W u f → Blend S W u g →
      Blend S W u (fun x ↦ (f x+g x)/2)

structure Admissible (m : Measure X) (S : I → X → X) (W : I → X → ℂ)
    (u : X → ℂ) : Prop where
  mp : ∀ i, MeasurePreserving (S i) m m
  phase : ∀ i, IsPhase (W i)
  meas : Measurable u
  bounds : ∀ x, ‖u x‖ ≤ 1

variable (a : Admissible m S W u)
include a

theorem Blend.meas (h : Blend S W u f) : Measurable f := by
  induction h with
  | seed => exact a.meas
  | pull _ i ih => exact (a.phase i).1.mul (ih.comp (a.mp i).measurable)
  | half _ _ ih ig => exact (ih.add ig).div_const _

theorem Blend.bounds (h : Blend S W u f) (x : X) : ‖f x‖ ≤ 1 := by
  induction h generalizing x with
  | seed => exact a.bounds x
  | pull _ i ih =>
    rw [act,norm_mul,(a.phase i).2,one_mul]
    exact ih _
  | @half f g _ _ ih ig =>
    rw [norm_div,Complex.norm_ofNat]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((norm_add_le _ _).trans ((add_le_add (ih x) (ig x)).trans_eq (by norm_num)))

theorem Blend.integrable [IsFiniteMeasure m] (h : Blend S W u f) :
    Integrable f m := test_int (h.meas a) (h.bounds a)

theorem Blend.square [IsFiniteMeasure m] (h : Blend S W u f) :
    Integrable (fun x ↦ ‖f x‖^2) m := by
  apply (integrable_const (1:ℝ)).mono'
    ((h.meas a).norm.pow_const _).aestronglyMeasurable
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith only [h.bounds a x,norm_nonneg (f x)]

end Hull
end PMix.Twist
