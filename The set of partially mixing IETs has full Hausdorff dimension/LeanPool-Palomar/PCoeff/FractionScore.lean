module

public import PCoeff.Visibility

/-! # Measuring improvement relative to the unclaimed cone -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}


def total (k : ℕ) := volume.real (cap (1 : Fin k → ℝ))

def fraction (r : Rows (Fin k)) (W : List (Arrow (Fin k))) (B m : ℝ)
    (p : Rows (Fin k)) (x : Fin k → ℝ) :=
  (weight x (visible r W B p x) - m) / (total k - m)

def Floor (r : Rows (Fin k)) (W : List (Arrow (Fin k))) (B m T : ℝ) :=
  ∀ p, Reach r p → ∀ x, Tall x → (∀ i, x i ≤ T) →
    m ≤ weight x (visible r W B p x)

theorem local_fraction (hm : m < total k) (hM : 0 < M) (h : Floor r W B m (D*M)) :
    Local r M D (fraction r W B m) where
  pos := hM
  safe p hp x hx h₁ := div_nonneg (sub_nonneg.mpr (h p hp x hx h₁)) (sub_nonneg.mpr hm.le)
  split _ he hf hw hl x hx := by
    unfold fraction
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right
      (hx.less_floor hw hl (he.split_weight hf hw hl hx (into_visible he) (into_visible hf)))
      (sub_nonneg.mpr hm.le)

def NormalizedEvent (r : Rows (Fin k)) (W : List (Arrow (Fin k))) : Qualifies (Fin k) :=
  fun M D g ↦ ∃ B m, m < total k ∧ D*M ≤ B ∧
    Floor r W B m (D*M) ∧ g = fraction r W B m

end Speed

end PMix.Fixed
