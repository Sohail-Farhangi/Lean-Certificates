module

public import PCoeff.FilRule
public import PCoeff.FilRetain
public import PCoeff.FilWin

/-! # The correction at the unique critical step -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}


def tariff (z X : Fin k → ℝ) (i j : Fin k) := |z j| * (X i - X j)

theorem last_charge (L : Loop q i w) (h : Walk r l q) (hr : r.Valid) (hf : Start r)
    (hw : Widths l Y X) (hl : 2*X i < X w) (h₀ : ∀ m, 0 < height q v m)
    (hb : ∀ m, m ≠ j → X i ≤ X m) (hj : ∀ f ∈ l, f.winner ≠ j)
    (he : e.winner = j) (ht : X j < X i) (z : Fin k → ℝ) :
    cutPrice r e Y (product ℝ l *ᵥ z) (X i) (good r Y (pole l w) (-X i)) =
      if faced e i w then tariff z X i j else 0 := by
  have hy : Y j = X j := by rw [(h.width_iff.mp hw).2,inert h hj]
  have hh := retained L h hr hf hw hl h₀ hb hj
    (show X i-X j ∈ Icc 0 (X i) from ⟨sub_nonneg.mpr ht.le,
      sub_le_self _ ((h.width_iff.mp hw).1 j).le⟩) e.loser
  rw [cutPrice,he,hy,inert h hj]
  cases hs : e.side
  · simp [hs,Rows.losing,hh.2,faced,tariff,mul_ite]
  simp [hs,Rows.losing,hh.1,faced,tariff,mul_ite]

end Strand

end Hinge

end Prism
end PMix.Fixed
