module

public import PCoeff.CavityBand

/-! # Membership criteria on the ordinary and distinguished coordinates -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Cavity
variable {f g : Fin k → ℕ} {N₀ : ℕ}


structure Tame (p : Rows (Fin k)) (i : Fin k) (x z : Fin k → ℝ) : Prop where
  pin : |x i| ≤ 4 ∧ |z i| ≤ 4 ∧ |position p.top z i| ≤ 8
  each : ∀ m, |x m| ≤ 4 ∧ |z m| ≤ 4 ∨
    position p.top (Pi.single m 1) i = 1 ∧ |x m| * |z m| ≤ 1 ∧
      |x m| * |position p.top z m| ≤ 1 ∧ |x m| * |position p.bottom z m| ≤ 1

theorem Band.both {a b : ℕ} (ha : Band s a) (hb : Band t b)
    (h : |s| ≤ 4 ∧ |t| ≤ 4 ∨ |s| * |t| ≤ 1) :
    |t| ≤ 8*(2:ℝ)^b / 2^a := by
  rcases h with h|h
  · simpa [ha.zero h.1] using hb.high
  exact ha.cap hb h

theorem Band.test {a b : ℕ} (ha : Band s a) (ht : |s| * |t| ≤ 1) (hh : 0 < a) :
    |t| ≤ 8*(2:ℝ)^b / 2^a := by
  rw [le_div_iff₀ (by positivity),mul_comm |t|]
  exact (mul_le_mul_of_nonneg_right (ha.low hh) (abs_nonneg _)).trans
    (ht.trans (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
