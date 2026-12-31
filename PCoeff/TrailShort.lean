module

public import PCoeff.TrailCover
public import PCoeff.TrailAnchor

/-! # Flags of normalized data at bounded widths -/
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

variable {S : Finset (Fin k)}


theorem flag_cap (hz : ∀ m, |z m| ≤ 1) (A : List (Fin k)) (m : Fin k) :
    |position A z m| ≤ A.length := by
  induction A with
  | nil => simp [position]
  | cons i A ih =>
    rw [position,List.length_cons,Nat.cast_add,Nat.cast_one]
    split
    · rw [abs_zero]; positivity
    exact (abs_add_le _ _).trans (by linarith [hz i])

theorem flag_short (hp : p.Valid) (hz : ∀ m, |z m| ≤ 1) (hx : |x m| ≤ 4) :
    constraint p x z (4*((k:ℝ)+1)) m := by
  have hs : max 1 |x m| ≤ 4 := max_le (by norm_num) hx
  have hh (A : List (Fin k)) (hn : A.Nodup) : |position A z m| ≤ (k:ℝ)+1 := by
    have he : A.length ≤ k := by simpa using hn.length_le_card
    exact (flag_cap hz A m).trans (by exact_mod_cast Nat.le_succ_of_le he)
  rw [mul_comm 4]
  exact ⟨mul_le_mul ((hz m).trans (by simp)) hs (by positivity) (by positivity),
    mul_le_mul (hh _ hp.1) hs (by positivity) (by positivity),
    mul_le_mul (hh _ hp.2.1) hs (by positivity) (by positivity)⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
