module

public import PCoeff.LoftBoth

/-! # The arithmetic of a single extra prefix value -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}


variable {w : Fin k}

def Two (p : Rows (Fin k)) (w : Fin k) :=
  ∀ v, height p v = 0 → ∀ i, position p.top v i = 0 ∨
    position p.top v i = position p.top v w

def Gap (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) (w : Fin k) :=
  ∀ {a b : ℝ} {n l : ℕ} {f g : Fin k → ℝ},
    a ∈ base x → b ∈ base x → Run p x f n d a → Run p x g l d b →
    height p (g-f) = 0 → position p.top (g-f) w ≠ 0 →
    2 ≤ |position p.top (g-f) w| + |adjustment (p.iet x) n l a b d|

def Floor (c v : ℝ) := 0 ≤ c ∧ 0 ≤ c+v ∧ (v = 0 → 1 ≤ c)

theorem combine {c v s : ℝ} (h₀ : Floor c v) (h₁ : Floor (c+s) v)
    (h₂ : v ≠ 0 → 2 ≤ |v| + |s|) : 2 ≤ 2*c + s + v := by
  by_cases hv : v = 0
  · linarith only [h₀.2.2 hv,h₁.2.2 hv,hv]
  refine (h₂ hv).trans ?_
  rcases le_total 0 v with h|h <;> rcases le_total 0 s with h'|h'
  · rw [abs_of_nonneg h,abs_of_nonneg h']
    linarith only [h₀.1]
  · rw [abs_of_nonneg h,abs_of_nonpos h']
    linarith only [h₁.1]
  · rw [abs_of_nonpos h,abs_of_nonneg h']
    linarith only [h₀.2.1]
  rw [abs_of_nonpos h,abs_of_nonpos h']
  linarith only [h₁.2.1]

end Loft
end Relay
end RankBand
end PMix.Fixed
