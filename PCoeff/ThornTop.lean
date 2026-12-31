module

public import PCoeff.ThornEstimate
public import PCoeff.ThornSigned
public import PCoeff.TideBoth

/-! # A dual vertical cutoff in full rank -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


theorem top_cost (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hi : PMix.Window.Independent x) (hf : Faithful p)
    (hz : product ℝ l *ᵥ z ∈ cone p) (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ K)
    (hpz : ∀ i, 0 < height p (product ℝ l *ᵥ z) i) (hk : 0 ≤ K)
    (hd : 0 ≤ d) (f : Fin k → ℝ) (s : ℝ) :
    billRow y (clipped (Suspend.up q z) (⌊∑ i, f i⌋₊*K)) d ≤
      (volumeLoss p x f s + (⌊∑ i, f i⌋₊:ℕ)*d)*K :=
  ((report h hp hw hz ht d).estimate h hp hw hk hd _).trans
    (mul_le_mul_of_nonneg_right (Rain.signed_sweep hp hw.positive hi hpz hf hd f s) hk)

end Tide
end RankBand
end PMix.Fixed
