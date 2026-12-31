module

public import PMix.PhaseSteer
public import PMix.HitClock

/-! # Integer changes of count coordinates and their dual action -/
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


variable (M : Matrix (Fin d) (Fin d) ℤ) {z w : Book d}

def shear (z : Book d) : Book d := fun b ↦ z (M *ᵥ b)

theorem shear_cont : Continuous (shear M) :=
  continuous_pi fun _ ↦ continuous_apply _

theorem shear_tuned (h : Tuned z) : Tuned (shear M z) where
  unit _ := h.unit _
  add a b := by rw [shear,Matrix.mulVec_add,h.add]; rfl

theorem read_coord (r : Fin d → ℝ) (v : Count d) : Clock.read r v = coord r v := by
  change (∑ i, r i * (v i:ℝ)) = ∑ i, v i • r i
  simp only [zsmul_eq_mul,mul_comm]

theorem shear_record (r : Fin d → ℝ) (t : ℝ) :
    shear M (record r t) = record (r ᵥ* M.map (Int.cast : ℤ → ℝ)) t := by
  funext a
  rw [shear,record,record,← read_coord,← read_coord,Clock.read_product]

theorem shear_steers {u r s : Fin d → ℝ} {c k : ℝ}
    (h : Steers u r c z w) (hk : r ᵥ* M.map (Int.cast : ℤ → ℝ) = k⁻¹ • s) :
    Steers u s (c*k) z (shear M w) := by
  intro a b hb
  apply h
  rw [← read_coord r,Clock.read_scaled hk,read_coord]
  rwa [← mul_assoc,← mul_inv]

end PMix.Twist
