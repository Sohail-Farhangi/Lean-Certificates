module

public import PMix.CutComplex

/-! # Elementary metric estimates for powers of unit complex numbers -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


open scoped ComplexConjugate

theorem power_bound {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (k : ℕ) :
    ‖a^k-b^k‖ ≤ (k:ℝ)*‖a-b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : a^(k+1) - b^(k+1) = (a^k-b^k)*a + b^k*(a-b) := by ring
    rw [he,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans ?_
    rwa [norm_mul,norm_mul,ha,norm_pow,hb,one_pow,one_mul,mul_one,add_le_add_iff_right]

theorem phase_ratio {a b : ℂ} (hb : ‖b‖ = 1) :
    ‖a*conj b - 1‖ = ‖a-b‖ := by
  have h : b * conj b = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hb]; norm_num
  rw [show a * conj b - 1 = (a-b)*conj b by rw [sub_mul,h],norm_mul,
    Complex.norm_conj,hb,mul_one]

def pairPhase (f : X → ℂ) (p : X × X) := f p.1 * conj (f p.2)

theorem mpairPhase {f : X → ℂ} (hf : Measurable f) : Measurable (pairPhase f) :=
  (hf.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (hf.comp measurable_snd))

omit [MeasurableSpace X] in
theorem pair_unit {f : X → ℂ} (hb : ∀ x, ‖f x‖ = 1) (p : X × X) :
    ‖pairPhase f p‖ = 1 := by simp [pairPhase,hb]

theorem diff_power (ν : Measure (X × X)) {f : X → ℂ} (hb : ∀ x, ‖f x‖ = 1) (k : ℕ) :
    diff ν (fun x ↦ f x ^ k) = ∫ p, ‖pairPhase f p ^ k - 1‖ ∂ν := by
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  change ‖f p.1 ^ k - f p.2 ^ k‖ = ‖pairPhase f p ^ k - 1‖
  rw [pairPhase,mul_pow,← map_pow,phase_ratio (by rw [norm_pow,hb,one_pow])]

end PMix.Twist
