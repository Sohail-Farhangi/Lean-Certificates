module

public import PCoeff.HarborShort
public import PCoeff.HarborPower
public import PCoeff.CutGeneric
public import PMix.LatticeWalk

/-! # Width independence and the fixed-time scale -/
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


open PMix.Window Matrix

theorem preceding (h : Walk p M r) (hi : Independent y) :
    Independent (product ℝ M *ᵥ y) := by
  intro v hv hn
  have he : v ᵥ* product ℝ M ≠ 0 := by
    intro he
    apply hn
    have hu := mul_nonsing_inv (product ℝ M) (by rw [h.det_product]; exact isUnit_one)
    have ht := congrArg (fun v ↦ v ᵥ* (product ℝ M)⁻¹) he
    simpa only [vecMul_vecMul,hu,vecMul_one,zero_vecMul] using ht
  rw [dotProduct_comm,dotProduct_mulVec,dotProduct_comm]
  exact hi _ ((h.lattice _).mpr hv) he

theorem scale_le (ha : 0 < a) (hc : a ≤ |s| * n) (hl : 8*u ≤ a)
    (hs : |s| ≤ u) (hb : volume.real (errorSet p x n s) ≤ u) :
    ∃ d : ℝ, 0 < d ∧ d ≤ |s| ∧ d * n = 8*u ∧
      d + 2 * volume.real (errorSet p x n s) < n * d := by
  have hn : (0:ℝ) < n := pos_of_mul_pos_right (ha.trans_le hc) (abs_nonneg _)
  have hu : 0 < u := (pos_of_mul_pos_left (ha.trans_le hc) hn.le).trans_le hs
  have hd : 8*u/n ≤ |s| := (div_le_iff₀ hn).mpr (hl.trans hc)
  refine ⟨8*u/n,by positivity,hd,div_mul_cancel₀ _ hn.ne',?_⟩
  rw [mul_div_cancel₀ _ hn.ne']
  linarith only [hd,hs,hb,hu]

end Harbor
end RankBand
end PMix.Fixed
