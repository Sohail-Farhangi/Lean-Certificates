module

public import PMix.GaugeVariation

/-! # Small seam probabilities bound the error in recovering an old phase -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


variable [IsProbabilityMeasure m] {a b p : X → ℂ}

def meanError (m : Measure X) (a : X → ℂ) := ∫ x, ‖a x-1‖ ∂m
def seams (b : X → ℂ) := {x | b x ≠ 1}

theorem gauge_error {a b p q : ℂ} (ha : ‖a‖ = 1) (hp : ‖p‖ = 1)
    (h : a*p = q*b) :
    ‖a-1‖ ≤ ‖q-p‖ + (if b = 1 then 0 else (2:ℝ)) := by
  by_cases hb : b = 1
  · rw [hb,mul_one] at h
    rw [ite_eq_left hb,add_zero,← h,← sub_one_mul,norm_mul,hp,mul_one]
  rw [ite_eq_right hb]
  refine (norm_sub_le _ _).trans ?_
  rw [ha,norm_one]
  linarith only [norm_nonneg (q-p)]

theorem mseams (hb : IsPhase b) : MeasurableSet (seams b) :=
  (measurableSet_eq_fun hb.1 measurable_const).compl

theorem powered_error {t : ℝ} (ht : Measurable (T.move t))
    (ha : IsPhase a) (hb : IsPhase b) (hp : IsPhase p)
    (h : ∀ x, a x * p x = p (T.move t x) * b x) (k : ℕ) :
    meanError m (fun x ↦ a x ^ k) ≤
      variation m T (fun x ↦ p x ^ k) t + m.real (seams b)*2 := by
  have hi : Integrable (fun x ↦ ‖p (T.move t x)^k-p x^k‖) m :=
    ((((hp.pow k).comp ht).int).sub (hp.pow k).int).norm
  have hj : Integrable ((seams b).indicator fun _ ↦ (2:ℝ)) m :=
    (integrable_const _).indicator (mseams hb)
  have hs : (∫ x, (seams b).indicator (fun _ ↦ (2:ℝ)) x ∂m) =
      m.real (seams b) * 2 := by
    rw [integral_indicator (mseams hb),setIntegral_const,smul_eq_mul]
  unfold variation meanError
  rw [← hs,← integral_add hi hj]
  refine integral_mono (((ha.pow k).int.sub (integrable_const _)).norm) (hi.add hj) ?_
  intro x
  have h' : a x ^ k * p x ^ k = p (T.move t x) ^ k * b x ^ k := by
    rw [← mul_pow,h, mul_pow]
  refine (gauge_error ((ha.pow k).2 x) ((hp.pow k).2 x) h').trans ?_
  change _ ≤ ‖p (T.move t x)^k - p x^k‖ + (seams b).indicator (fun _ ↦ (2:ℝ)) x
  by_cases he : b x = 1
  · simp [seams,he]
  rw [indicator_of_mem (show x ∈ seams b from he)]
  split <;> linarith

end PMix.Twist
