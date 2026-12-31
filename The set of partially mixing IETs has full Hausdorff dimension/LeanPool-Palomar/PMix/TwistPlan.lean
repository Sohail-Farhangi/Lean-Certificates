module

public import PMix.TwistAlone

/-! # Finite binary averages of translates -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


inductive Plan where
  | time (q : ℚ)
  | half (p r : Plan)

namespace Plan

def eval (f : ℚ → ℂ) : Plan → ℂ
  | time q => f q
  | half p r => (eval f p + eval f r)/2

def delay (q : ℚ) : Plan → Plan
  | time t => time (q+t)
  | half p r => half (delay q p) (delay q r)

def Forward : Plan → Prop
  | time q => 0 ≤ q
  | half p r => Forward p ∧ Forward r

theorem schedule (p : Plan) : ∃ a : ℚ, ∀ q ≥ a, (p.delay q).Forward := by
  induction p with
  | time t => exact ⟨-t,fun q h ↦ show 0 ≤ q+t by linarith⟩
  | half p r ih ir =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ir
    exact ⟨max a b,fun q h ↦ ⟨ha _ ((max_le_iff.mp h).1),hb _ ((max_le_iff.mp h).2)⟩⟩

theorem scaled (p : Plan) (q : ℚ) (f g : ℚ → ℂ) (z : ℂ)
    (h : ∀ t, f (q+t) = z*g t) : (p.delay q).eval f = z * p.eval g := by
  induction p with
  | time t => exact h t
  | half p r ih ir =>
    rw [delay,eval,eval,ih,ir]
    ring

theorem bounded (p : Plan) {f : ℚ → ℂ} (h : ∀ q, ‖f q‖ ≤ 1) : ‖p.eval f‖ ≤ 1 := by
  induction p with
  | time t => exact h t
  | half p r ih ir =>
    rw [eval,norm_div,Complex.norm_ofNat]
    refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_
    linarith [norm_add_le (p.eval f) (r.eval f)]

theorem meas (p : Plan) {f : X → ℚ → ℂ} (h : ∀ q, Measurable (fun x ↦ f x q)) :
    Measurable fun x ↦ p.eval (f x) := by
  induction p with
  | time t => exact h t
  | half p r ih ir => exact (ih.add ir).div_const _

end Plan
end PMix.Twist
