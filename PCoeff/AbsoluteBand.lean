module

public import PCoeff.AbsoluteHits

/-! # Comparing the frequency bands on the two spaces -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge


theorem inc_lower [NeZero B.dim] {δ : ℝ} (h : Direction δ x) :
    δ * Wedge.total x ≤ Wedge.total (x ᵥ* B.inc) := by
  have hg (i) : 0 ≤ (x ᵥ* B.inc) i := by rw [B.inc_row]; apply h.nonneg
  refine le_trans ?_ (single_le_sum (fun i _ ↦ hg i) (Finset.mem_univ 0))
  rw [B.inc_row]
  exact h.spread _

theorem inc_band [NeZero B.dim] {δ C E : ℝ} (h : Direction δ x) (hd : 0 < δ)
    (hC : 0 < C) (he : C / δ ≤ E) (ht : t ∈ band C x) :
    t ∈ band E (x ᵥ* B.inc) := by
  refine ⟨?_,(mul_le_mul_of_nonneg_left (B.inc_total h.nonneg) (abs_nonneg t)).trans ht.2⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (B.inc_lower h) (abs_nonneg t))
  rw [mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht.1 hd.le)
  have h₀ := (div_pos hC hd).trans_le he
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [(div_le_iff₀ hd).mp he]

end Frame

end Absolute

end PMix.Fixed
