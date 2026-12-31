module

public import PCoeff.BankFacing
public import PCoeff.BankCross
public import PCoeff.BankStable

/-! # Credits at a wide terminal interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


def credit (D : ℝ) (p : Rows (Fin k)) (x h : Fin k → ℝ) (w : Fin k) :=
  (if |p.jump x w| = tails D p x then x w - D else tails D p x) * h w

def bill (D T : ℝ) (p : Rows (Fin k)) (x h : Fin k → ℝ) (w : Fin k) :=
  min (cap k D T) (credit D p x h w)

theorem tails_ge (p : Rows (Fin k)) (D : ℝ) (hx : ∀ i, 0 < x i) :
    0 ≤ tails D p x := add_nonneg (tail_ge hx ..) (tail_ge hx ..)

theorem tails_le (hp : p.Valid) (hd : 0 < D) (x : Fin k → ℝ) :
    tails D p x ≤ 2*k*D := by
  unfold tails
  linarith only [tail_small hd x hp.1,tail_small hd x hp.2.1]

theorem credit_ge (p : Rows (Fin k)) (hx : ∀ i, 0 < x i) (hh : Safe D T x h)
    (hw : D < x w) : 0 ≤ credit D p x h w := by
  unfold credit
  apply mul_nonneg _ (hh.1 _).le
  split
  · exact sub_nonneg.mpr hw.le
  exact tails_ge p _ hx

theorem credit_suffix (hf : facing p w U) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hw : D < x w) (h : Fin k → ℝ) :
    credit D p x h w =
      (if thin D x U then x w - D else tail D x U) * h w := by
  simp only [credit,hf.distance hp hx,hf.tails_eq hw,(tail_below hx _ _).2]

end Bank

end Traverse
end PMix.Fixed
