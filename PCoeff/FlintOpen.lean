module

public import PCoeff.BankCross
public import PCoeff.BankAfter

/-! # Wide-column thresholds across the last effective arrow -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Flint
open Prism Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}

variable {L : List (Arrow (Fin k))} {D E : ℝ} {H : Fin k → ℝ}


def Opened (D E : ℝ) (x H : Fin k → ℝ) := ∃ i, E < H i * (x i-D)

theorem closed (h : ¬ Opened D E x H) (i : Fin k) : H i * (x i-D) ≤ E :=
  not_lt.mp fun hi ↦ h ⟨i,hi⟩

theorem raised (he : 0 ≤ E) (hz : 0 ≤ c) (hc : c ≤ H i) (h : ¬ Opened D E x H) :
    c * (x i - D) ≤ E := by
  rcases le_total D (x i) with hh|hh
  · exact (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hh)).trans (closed h _)
  exact (mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr hh)).trans he

theorem back (hs : Step p e q) (hx : WidthStep e x y)
    (hz : ∀ i, 0 < H i) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hc : ¬ Opened D E y (H ᵥ* e.matrix ℝ)) :
    ¬ Opened (2*D) (2*E) x H := by
  have hm (i) : H i ≤ (H ᵥ* e.matrix ℝ) i := by
    rw [Pairs.apply_row,Pairs.move]
    split
    · exact le_add_of_nonneg_right (hz _).le
    exact le_rfl
  rintro ⟨i,hi⟩
  have h₁ := raised he (hz i).le (hm i) hc
  rcases eq_or_ne i e.winner with h|h
  · subst i
    have hl : H e.winner ≤ (H ᵥ* e.matrix ℝ) e.loser := by
      rw [Pairs.apply_row,Pairs.move,ite_eq_left rfl]
      exact le_add_of_nonneg_left (hz _).le
    have h₂ := raised he (hz e.winner).le hl hc
    rw [hx.2.2.1] at h₁
    rw [hx.2.2.2 _ hs.1.symm] at h₂
    linarith only [h₁,h₂,hi]
  rw [hx.2.2.2 _ h] at h₁
  linarith only [h₁,hi,mul_nonneg (hz i).le hd,he]

end Flint
end Harbor
end RankBand
end PMix.Fixed
