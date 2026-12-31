module

public import PCoeff.AbsoluteSupport
public import PCoeff.AbsoluteFractions

/-! # Existence of independent nonnegative representatives -/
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


theorem active_within (hx : 0 ≤ x) : Within (active x) x := by
  intro i hi
  exact le_antisymm (le_of_not_gt fun h ↦ hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (hx i)

theorem Independent.grid (hs : Independent p s) (hp : p.Valid)
    (hx : Within s x) (hg : Grid (height p x)) : Grid x := by
  have hk := hs (remainder p x) (fun i hi ↦ remainder_zero (hx i hi)) (remainder_ker hp hg)
  simpa only [hk,sub_zero] using remainder_grid p x

theorem positive_ker (h : ¬Independent p s) :
    ∃ y, Within s y ∧ height p y = 0 ∧ ∃ i, 0 < y i := by
  unfold Independent at h
  push Not at h
  obtain ⟨y,hy,hh,hn⟩ := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  rcases lt_or_gt_of_ne hi with h|h
  · refine ⟨-y,fun j hj ↦ by simp [hy j hj],?_,i,neg_pos.mpr h⟩
    exact (map_neg (row p) y).trans (by change -height p y = 0; rw [hh,neg_zero])
  exact ⟨y,hy,hh,i,h⟩

theorem reduce (p : Rows (Fin k)) {x : Fin k → ℝ} (hx : 0 ≤ x) :
    ∃ y, 0 ≤ y ∧ height p y = height p x ∧ Independent p (active y) := by
  by_cases h : Independent p (active x)
  · exact ⟨x,hx,rfl,h⟩
  obtain ⟨y,hy,hk,hn⟩ := positive_ker h
  obtain ⟨t,ht,hs⟩ := trim hx hy hn
  obtain ⟨z,hz,he,hi⟩ := reduce p ht
  refine ⟨z,hz,he.trans ?_,hi⟩
  change row p (x - t • y) = row p x
  change row p y = 0 at hk
  rw [map_sub,map_smul,hk,smul_zero,sub_zero]
termination_by (active x).card
decreasing_by exact card_lt_card hs

end Absolute

end PMix.Fixed
