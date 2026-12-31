module

public import PCoeff.MosaicRepeat
public import PCoeff.MosaicStride

/-! # Reduction to the first period -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}


def phase (d t : ℝ) := t - ⌊t/d⌋₊ * d

theorem phase_meas (d : ℝ) : Measurable (phase d) := by
  unfold phase
  fun_prop

theorem phase_small (ht : t ∈ Ico 0 d) : phase d t = t := by
  have hd := ht.1.trans_lt ht.2
  have he : ⌊t/d⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hd).mpr ht.2)
  simp [phase,he]

theorem phase_add (hd : 0 < d) (ht : 0 ≤ t) (m : ℕ) :
    phase d (t+m*d) = phase d t := by
  rw [phase,phase,add_div,mul_div_cancel_right₀ _ hd.ne',
    Nat.floor_add_natCast (div_nonneg ht hd.le)]
  push_cast
  ring

theorem Rail.phase_iet (h : Rail p w) (hx : ∀ i, 0 < x i)
    (hd : 0 < period p w x) (ht : t ∈ piece p.top x w) :
    phase (period p w x) (p.iet x t) = phase (period p w x) t := by
  have he := phase_add hd (sub_nonneg.mpr ht.1) 1
  rw [Nat.cast_one,one_mul,show period p w x = position p.top x w from rfl,
    sub_add_cancel] at he
  rw [h.iet hx ht]
  exact he.symm

end Mosaic

end PMix.Fixed
