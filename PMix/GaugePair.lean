module

public import PMix.OrbitUnit

/-! # Cancellation of a unit transfer function in pair quotients -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


open scoped ComplexConjugate

theorem mixed {a b p q : ℂ} (hp : ‖p‖ = 1) (hb : ‖b‖ = 1)
    (h : a*p = q*b) : ‖q-p‖ ≤ ‖a-1‖+‖b-1‖ := by
  have hh : (q-p)*b = (a-b)*p := by rw [sub_mul,← h,sub_mul,mul_comm p b]
  have he := congrArg norm hh
  rw [norm_mul,norm_mul,hp,hb,mul_one,mul_one] at he
  rw [he,← norm_sub_rev 1 b]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

omit [MeasurableSpace X] in
theorem paired {a b p q : X → ℂ} (h : ∀ x, a x * p x = q x * b x) (z : X × X) :
    pairPhase a z * pairPhase p z = pairPhase q z * pairPhase b z := by
  unfold pairPhase
  rw [mul_mul_mul_comm,← map_mul,h,h,map_mul,mul_mul_mul_comm]

omit [MeasurableSpace X] in
theorem pair_gap {a b p q : X → ℂ} (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ x, ‖b x‖ = 1)
    (hp : ∀ x, ‖p x‖ = 1) (h : ∀ x, a x * p x = q x * b x) (z : X × X) :
    ‖pairPhase q z - pairPhase p z‖ ≤ ‖a z.1 - a z.2‖ + ‖b z.1 - b z.2‖ := by
  have he := mixed (pair_unit hp z) (pair_unit hb z) (paired h z)
  unfold pairPhase at he
  rw [phase_ratio (ha _),phase_ratio (hb _)] at he
  exact he

end PMix.Twist
