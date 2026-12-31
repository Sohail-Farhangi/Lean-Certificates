module

public import PCoeff.MosaicBridge

/-! # A score equation for the bridge -/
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

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)


def toll (x y : Space k) := penalty p I.a I.b (Z.head x) (Z.suspended y)

def target (n : ℕ) (x y : Space k) (u : ℝ) :=
  Z.toll x y = u * (height p y ⬝ᵥ scene (Z.gap n) x)

theorem equation (ht : Z.target n x y u) :
    penalty p I.a I.b (Z.sized n x) (undo Z.front y) =
      u * (height p y ⬝ᵥ scene (Z.gap n) x) := by
  rw [sized,penalty_stretch]
  exact ht

include C

theorem head_pos (hx : x ∈ slice J) (i : Fin k) : 0 < Z.head x i :=
  C.left.product_pos (slice_normal C hx).1 i

theorem period_one (hx : x ∈ slice J) : 1 ≤ period p I.b (Z.head x) := by
  have hi : 1 ≤ Z.head x I.a := by
    rw [← hx.2.2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact le_mul_of_one_le_left (hx.2.1 j) (one_le_product (C.lp I.a j))
  rw [period,I.axis.2.2.1,position,ite_eq_right I.axis.2.1.symm]
  exact hi.trans (le_add_of_nonneg_right (position_nonneg _ _ (Z.head_pos C hx)))

theorem sized_pos (hx : x ∈ slice J) (n : ℕ) (i : Fin k) :
    0 < Z.sized n x i := by
  rw [sized,← stretch_eq I.axis (Z.grow n)]
  exact (Z.grow n).1.product_pos (Z.head_pos C hx) i

include hs in
theorem wins (hx : x ∈ slice J) (hn : 0 < n) (ht : Z.target n x y u) :
    ∃ f, Wins (Z.gap n) u x y f := by
  have ha := span_stretch (zero_lt_one.trans_le (Z.period_one C hx)) (Z.head_pos C hx _) hn
  refine ⟨_,first_wins C hs Z.pad I.axis ((Z.grow n).1.append C.left) (Z.form n)
    (fun i j ↦ (C.lp i j).trans_le (entry_right _ _ _ _)) (Z.sized_pos C hx n)
    (Z.actual n x) hx ?_ (Z.equation ht)⟩
  rw [sized,period_stretch (rail_of I.axis)]
  exact ha.1.trans ha.2

end Bridge

end Mosaic

end PMix.Fixed
