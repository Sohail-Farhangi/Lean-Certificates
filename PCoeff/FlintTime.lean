module

public import PCoeff.FlintWide
public import PCoeff.TraversePair

/-! # A wide tower gives a lower bound on the comparison time -/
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

namespace Flint
open Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem time (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hc : ∀ j, height p z j ≤ 1) (ht : ∀ j, 0 < height q (undo M z) j)
    (hs : |p.jump x ⬝ᵥ f| ≤ d)
    (hl : missed p x f < height q (undo M z) i * (y i - d)) :
    height q (undo M z) i ≤ height p z ⬝ᵥ f := by
  rw [missed_eq hp hx.1 rfl] at hl
  have hr := hl.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hs _) (ht i).le)
  obtain ⟨a,b,ha,_,U,hU,hf,hv⟩ := wide h hp hw hx hc (ht i).le hr
  rw [undo_height h hp] at ht ⊢
  have he := transport_area h hp (undo M f) z
  rw [cancel h,← roof_eq (h.valid hp) hv,undo_height h hp] at he
  rw [he]
  cases U with
  | nil => contradiction
  | cons j U =>
    rw [follows] at hf
    have hq := h.valid hp
    obtain rfl := piece_unique (h.width_iff.mp hw).1 ha hf.1 (hq.2.2 i).1 (hq.2.2 j).1
    change _ ≤ cost _ _
    rw [show i::U = [i]++U from rfl,cost_add,cost_one]
    exact le_add_of_nonneg_right (cost_nn ht _)

end Flint
end Harbor
end RankBand
end PMix.Fixed
