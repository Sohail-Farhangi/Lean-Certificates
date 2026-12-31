module

public import PMix.PhaseBook

/-! # Agreement of characters on rescaled periods -/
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


def Steers (r s : Fin d → ℝ) (c : ℝ) (z w : Book d) :=
  ∀ a b, coord r a = c⁻¹ * coord s b → z a = w b

variable {r s : Fin d → ℝ} {c : ℝ} {z w u v : Book d}

theorem Steers.pow (h : Steers r s c z w) (k : ℕ) : Steers r s c (z^k) (w^k) := by
  intro a b hab
  simp only [Pi.pow_apply,h a b hab]

theorem Steers.quotient (h : Steers r s c z w) (k : Steers r s c u v) :
    Steers r s c (quotient z u) (quotient w v) := by
  intro a b hab
  rw [Twist.quotient,Twist.quotient,h a b hab,k a b hab]

theorem Steers.cancel (h : Steers r s c z w) (hz : Tuned z) {a p q b : Count d}
    (he : coord r a + coord r p - coord r q = c⁻¹ * coord s b) :
    z a * z p = z q * w b := by
  have hx := h (a+p-q) b (by rw [map_sub,map_add];exact he)
  rw [← hx,← hz.add,← hz.add,show q+(a+p-q)=a+p by abel]

end PMix.Twist
