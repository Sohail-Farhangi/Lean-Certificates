module

public import PCoeff.FlintGap
public import PCoeff.FlintCoordinate

/-! # An interior return forces the dual vector to have one sign -/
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
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem InTower.negative (hw : InTower p M f i) (h : Walk p M q) (hp : p.Valid)
    (hx : Widths M x y) (hs : p.jump x ⬝ᵥ f < 0) (j : Fin k) :
    (Pi.single i 1 : Fin k → ℝ) j ≤ (-height q (undo M f)) j := by
  have he := transport_jump h hp y (undo M f)
  rw [← (h.width_iff.mp hx).2,cancel h,Arc.dual (h.valid hp)] at he
  have ht : 0 < (-height q (undo M f)) ⬝ᵥ y := by rw [neg_dotProduct,← he]; exact neg_pos.mpr hs
  exact coordinate (fun _ hh ↦ orientation (fun z hz ↦ by
    rw [neg_dotProduct,abs_neg]; exact hw.gap h hp z hz) (h.width_iff.mp hx).1 ht hh) j

theorem InTower.positive (hw : InTower p M f i) (h : Walk p M q) (hp : p.Valid)
    (hx : Widths M x y) (hs : 0 < p.jump x ⬝ᵥ f) (j : Fin k) :
    (Pi.single i 1 : Fin k → ℝ) j ≤ height q (undo M f) j := by
  have he := transport_jump h hp y (undo M f)
  rw [← (h.width_iff.mp hx).2,cancel h,Arc.dual (h.valid hp)] at he
  exact coordinate (fun _ hh ↦ orientation (hw.gap h hp) (h.width_iff.mp hx).1
    (hs.trans_eq he) hh) j

end Flint
end Harbor
end RankBand
end PMix.Fixed
