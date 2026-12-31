module

public import PMix.TwistPlan
public import PMix.WeakTwo

/-! # Continuity and integration of a finite forward plan -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}

open Tower Period
open scoped ComplexConjugate Classical Matrix
variable {d : ℕ}


namespace Plan

theorem varying {W : Type*} {s : Filter W} {f : W → ℚ → ℂ} {g : ℚ → ℂ}
    {v : Plan} (hv : v.Forward)
    (h : ∀ q, 0 ≤ q → Tendsto (fun w ↦ f w q) s (𝓝 (g q))) :
    Tendsto (fun w ↦ v.eval (f w)) s (𝓝 (v.eval g)) := by
  induction v with
  | time q => exact h q hv
  | half p r hp hr => exact ((hp hv.1).add (hr hv.2)).div_const _

theorem fixedMean [IsFiniteMeasure m] {f : X → ℚ → ℂ} {z : ℂ}
    (hf : ∀ q, Measurable (fun x ↦ f x q)) (hb : ∀ x q, ‖f x q‖ ≤ 1)
    (h : ∀ q, (∫ x, f x q ∂m) = z) (v : Plan) :
    (∫ x, v.eval (f x) ∂m) = z := by
  have hi (p : Plan) : Integrable (fun x ↦ p.eval (f x)) m :=
    test_int (p.meas hf) (fun x ↦ p.bounded (hb x))
  induction v with
  | time q => exact h q
  | half p r hp hr =>
    simp only [eval]
    rw [integral_div,integral_add (hi p) (hi r),hp,hr]
    ring

end Plan

end PMix.Twist
