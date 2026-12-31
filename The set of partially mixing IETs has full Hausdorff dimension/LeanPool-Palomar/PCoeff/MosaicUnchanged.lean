module

public import PCoeff.MosaicStretch

/-! # Quantities unaffected by lengthening the long piece -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)


theorem clear_stretch (h : Rail p w) (he : Clear p w z D δ x) (hz : z w = 0)
    (m : ℕ) : Clear p w z D δ (stretch p w m x) := by
  intro u hu hl
  rw [period_stretch h,stretch,dotProduct_add,dotProduct_smul,dot_atom,hz,smul_zero,add_zero]
  exact he _ hu hl

theorem penalty_stretch (p : Rows (Fin k)) (o w : Fin k) (x y : Space k) (m : ℕ) :
    penalty p o w (stretch p w m x) y = penalty p o w x y := by
  unfold penalty
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : mismatch p o w (stretch p w m x) i = mismatch p o w x i := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split
    next h => exact other h.1 _ _ _
    rfl
  rw [he]

theorem span_stretch (hp : 0 < period p w x) (hx : 0 < x w) (hn : 0 < n) :
    2 * period p w x ≤ 2 * (n * period p w x) ∧
    2 * (n * period p w x) ≤ stretch p w (2*n) x w := by
  constructor
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le (by exact_mod_cast hn))
      (by norm_num)
  rw [at_w,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact le_add_of_nonneg_left hx.le

end Mosaic

end PMix.Fixed
