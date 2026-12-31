module

public import PCoeff.CavityRadius

/-! # Two-sided dyadic index of a real coordinate -/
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


structure Band (s : ℝ) (n : ℕ) : Prop where
  high : |s| ≤ 8*2^n
  low : 0 < n → (2:ℝ)^n ≤ |s|
  zero : |s| ≤ 4 → n = 0

theorem choose_band (s : ℝ) : ∃ n, Band s n := by
  by_cases hs : |s| ≤ 4
  · exact ⟨0,⟨by norm_num; linarith,by simp,by simp⟩⟩
  obtain ⟨n,hn,hh⟩ := dyad_point s
  rw [max_eq_right (show 1 ≤ |s| by linarith)] at hn hh
  exact ⟨n,⟨by linarith [show (0:ℝ) < 2^n by positivity],fun _ ↦ hn,fun hv ↦ (hs hv).elim⟩⟩

theorem Band.disjoint {a b : ℕ} (ha : Band s a) (hb : Band t b)
    (ht : |s| * |t| ≤ 1) (h : 0 < a) : b = 0 := by
  have he := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=a)
  exact hb.zero ((le_mul_of_one_le_left (abs_nonneg _) (he.trans (ha.low h))).trans
    (ht.trans (by norm_num)))

theorem Band.cap {a b : ℕ} (ha : Band s a) (hb : Band t b)
    (ht : |s| * |t| ≤ 1) : |t| ≤ 8*(2:ℝ)^b / 2^a := by
  rcases Nat.eq_zero_or_pos a with he|he
  · simpa [he] using hb.high
  rw [le_div_iff₀ (by positivity),mul_comm |t|]
  exact (mul_le_mul_of_nonneg_right (ha.low he) (abs_nonneg _)).trans
    (ht.trans (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
