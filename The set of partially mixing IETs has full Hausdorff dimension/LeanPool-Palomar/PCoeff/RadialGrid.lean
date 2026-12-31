module

public import PCoeff.Slab

/-! # Packing a grid along each selected ray -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]


def levels (b : ℝ) := ⌊1/b⌋₊ + 1
def radial (H b : ℝ) (i : Fin (levels b)) := 1 + 3*H*b*i.val

theorem rich (hb : 0 < b) : 1 ≤ (levels b:ℝ)*b := by
  rw [← div_le_iff₀ hb]
  simpa only [levels,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (1/b)).le

theorem scalars (hH : 1 ≤ H) (hb : 0 < b) (i : Fin (levels b)) :
    radial H b i ∈ Icc (1:ℝ) (1+3*H) := by
  have h := zero_le_one.trans hH
  have hi : i.val ≤ ⌊1/b⌋₊ := Nat.le_of_lt_succ i.isLt
  have hi' := (le_div_iff₀ hb).mp ((Nat.cast_le (α:=ℝ) |>.mpr hi).trans
    (Nat.floor_le (by positivity)))
  unfold radial
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith [mul_le_mul_of_nonneg_left hi' h]⟩

theorem grid_inj (hH : 1 ≤ H) (hb : 0 < b) {i j : Fin (levels b)}
    (h : |radial H b i-radial H b j| ≤ H*(2*b)) : i = j := by
  have hp := mul_pos (zero_lt_one.trans_le hH) hb
  have hh := abs_le.mp h
  unfold radial at hh
  rcases lt_trichotomy i.val j.val with h'|h'|h'
  · have hc : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h'
    linarith only [hh.1,mul_le_mul_of_nonneg_left hc hp.le,hp]
  · exact Fin.ext h'
  have hc : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h'
  linarith only [hh.2,mul_le_mul_of_nonneg_left hc hp.le,hp]

end Upper

end Radial

end PMix.Fixed
