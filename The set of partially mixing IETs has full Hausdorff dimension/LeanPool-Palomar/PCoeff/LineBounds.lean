module

public import PCoeff.LineBit

/-! # Coefficient bounds for a tested itinerary interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}


def limit (p : Rows (Fin k)) (N : ℕ) := price p N + price p N

theorem bits (p : Rows (Fin k)) (hL : L.length+1 ≤ fee p)
    (i : Fin k) (hw : w.length ≤ N) :
    Line (limit p N) (beginAt p L i w) ∧ Line (limit p N) (endAt p L i w) := by
  have hl := fee_le p N
  have ht : price p w.length ≤ price p N :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hw 1)
  have h := ((offset_bound p w).mono ht).pos
  obtain ⟨hu,hv⟩ := leg_bound p w
  unfold limit
  exact ⟨((line_pos L i).mono (by omega)).max ((hu.mono ht).add h),
    (((line_pos L i).add (coord i)).mono (by omega)).min ((hv.mono ht).add h)⟩

theorem gains (p : Rows (Fin k)) (hL : L.length+1 ≤ fee p)
    (i : Fin k) (hw : w.length ≤ N) :
    Line (limit p N + limit p N) (gain p L i w) :=
  let ⟨h,g⟩ := bits p hL i hw
  (g.sub h).pos

end Pencil

end PMix.Fixed
