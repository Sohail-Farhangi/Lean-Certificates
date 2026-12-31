module

public import PCoeff.AbsoluteBasic
public import PCoeff.LineageFit

/-! # Restriction of heights preserves all lattice misses -/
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


theorem inc_norm (x : Row k) : ‖x ᵥ* B.inc‖ ≤ ‖x‖ := by
  apply bound_row (norm_nonneg _)
  intro i
  rw [B.inc_row]
  exact abs_entry _ _

theorem inc_away {η : ℝ} (h : away η (x ᵥ* B.inc)) : away η x := by
  intro z hz
  have he := h _ (B.grid_inc hz)
  rw [← sub_vecMul] at he
  exact he.trans_le (B.inc_norm _)

theorem inc_hits {H : ℕ → Row k} {G : ℕ → Row B.dim} (h : ∀ i, G i = H i ᵥ* B.inc)
    (η t : ℝ) (b m : ℕ) :
    (hits G η t b m).card ≤ (hits H η t b m).card := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rw [h,← smul_vecMul] at he
  exact mem_filter.mpr ⟨hi,B.inc_away he⟩

theorem inc_total (hx : ∀ i, 0 ≤ x i) : Wedge.total (x ᵥ* B.inc) ≤ Wedge.total x := by
  simp only [Wedge.total,B.inc_row]
  rw [← Finset.sum_image B.idx_inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ hx i)

end Frame

end Absolute

end PMix.Fixed
