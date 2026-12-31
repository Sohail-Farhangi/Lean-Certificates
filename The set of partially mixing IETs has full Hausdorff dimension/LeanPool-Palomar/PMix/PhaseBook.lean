module

public import PMix.HullCoboundary
public import PMix.PeriodVertical
public import PMix.TowerPhase

/-! # The compact phase space as characters of the count group -/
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


abbrev Count (d : ℕ) := Fin d → ℤ
abbrev Book (d : ℕ) := Count d → ℂ

structure Tuned (z : Book d) : Prop where
  unit : ∀ c, ‖z c‖ = 1
  add : ∀ c b, z (c+b) = z c * z b

variable {z w : Book d}

theorem Tuned.zero (h : Tuned z) : z 0 = 1 := by
  have ht := h.add 0 0
  rw [zero_add] at ht
  exact (mul_left_cancel₀ (show z 0 ≠ 0 by intro ho; simpa [ho] using h.unit 0)
    (ht.symm.trans (mul_one _).symm))

def record (v : Fin d → ℝ) (t : ℝ) : Book d := fun c ↦ phase (t*coord v c)

theorem record_tuned (v : Fin d → ℝ) (t : ℝ) : Tuned (record v t) where
  unit _ := norm_phase _
  add c b := by simp only [record,map_add,mul_add,phase_add]

def quotient (z w : Book d) : Book d := fun c ↦ z c * conj (w c)

theorem Tuned.quotient (h : Tuned z) (k : Tuned w) : Tuned (quotient z w) where
  unit c := by simp [Twist.quotient,h.unit,k.unit]
  add c b := by simp only [Twist.quotient,h.add,k.add,map_mul]; ring

theorem Tuned.pow (h : Tuned z) (j : ℕ) : Tuned (z^j) where
  unit c := by simp [h.unit,norm_pow]
  add c b := by simp only [Pi.pow_apply,h.add,mul_pow]

theorem record_continuous (v : Fin d → ℝ) : Continuous (record v) := by
  refine continuous_pi fun c ↦ ?_
  unfold record phase
  fun_prop

end PMix.Twist
