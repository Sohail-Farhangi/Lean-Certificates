module

public import PCoeff.MosaicMark
public import PCoeff.MosaicPhase

/-! # Reading the next n visits off the long label -/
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

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


def scan (p : Rows (Fin k)) (w : Fin k) (x z : Fin k → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t =>
    let a := phase (period p w x) t
    mark p x z a + scan p w x z n (p.iet x a)

theorem scan_meas (p : Rows (Fin k)) (w : Fin k) (x z : Fin k → ℝ) (n : ℕ) :
    Measurable (scan p w x z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hf := phase_meas (period p w x)
    exact ((mark_meas p x z).comp hf).add (ih.comp ((measurable_iet p x).comp hf))

theorem scan_abs (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hc : 0 ≤ C) (hz : ∀ j, |z j| ≤ C) (w : Fin k) (n : ℕ) (t : ℝ) :
    |scan p w x z n t| ≤ n*C := by
  induction n generalizing t with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,Nat.cast_succ,add_mul,one_mul,add_comm _ C]
    exact (abs_add_le ..).trans (add_le_add (mark_bound hp hx hc hz _) (ih _))

end Mosaic

end PMix.Fixed
