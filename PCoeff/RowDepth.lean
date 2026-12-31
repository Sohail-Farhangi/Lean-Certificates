module

public import PCoeff.RowBounds

/-! # Strict counts in the two endpoint lists -/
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


namespace Relay
variable {j o : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

namespace RowArc

variable (h : SplitPair T P Q m n L c A B)
include h


theorem SplitPair.bits : 1-c = 0 ∨ 1-c = 1 := by
  rcases h.cost.unit with h₁|h₁ <;> simp [h₁]

theorem SplitPair.low_count (ht : 0 < t) : tally A t = c + coreRank T n P.lo t := by
  rw [h.left,h.low.padded_count (not_zero _) h.cost.unit,probe,ite_eq_left ht,mul_one,add_comm]

theorem SplitPair.high_count (ht : t ≤ L) : tally B t = coreRank T m P.hi t := by
  rw [h.right,h.high.padded_count (not_length _) h.bits,probe,ite_eq_right ht.not_gt,mul_zero,add_zero]

theorem SplitPair.at_zero : load A B 0 = 0 := by
  rw [load,tally,tally,prefix_empty (fun _ hx ↦ (h.start_bounds hx).1),
    prefix_empty (fun _ hx ↦ (h.stop_bounds hx).1.le),sub_zero]

theorem SplitPair.at_cut (ht : t ∈ Ioc 0 L) :
    load A B t = stock T P m n c t := by
  rw [load,h.low_count ht.1,h.high_count ht.2,coreRank,coreRank,
    stock,shade,delta,band,sub_sub_cancel]
  ring

theorem SplitPair.with_left (ht : t ∈ Ioc 0 L) (he : Fresh P A B) :
    load (insert P.lo A) (insert P.hi B) t = depth T P m n c t := by
  rw [he.mass,h.at_cut ht,stock,shade,depth]
  ring

theorem SplitPair.with_right (ht : t ∈ Ioc 0 L) (he : Fresh Q A B) :
    load (insert Q.lo A) (insert Q.hi B) t =
      stock T P m n c t + band Q.hi (Q.hi-Q.lo) t := by
  rw [he.mass,h.at_cut ht]

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
