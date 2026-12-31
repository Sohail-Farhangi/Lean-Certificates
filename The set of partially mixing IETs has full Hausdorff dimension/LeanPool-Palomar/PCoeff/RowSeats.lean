module

public import PCoeff.RowCharge
public import PCoeff.RowBounds

/-! # The slot number at an event of either orbit -/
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


theorem SplitPair.open_at (hj : 0 < j) (hl : j < n) :
    seats T P Q m n (T^[j] P.lo) = ticket T Q P.lo n j := by
  have hn : T^[j] P.lo ∉ pool T P.hi m := by
    intro hv
    obtain ⟨i,_,hi,he⟩ := mem_pool.mp hv
    exact h.far j hl.le i hi.le he.symm
  rw [seats,h.low.charge_at hj hl,charge_out hn,sub_zero,add_zero]

theorem SplitPair.shut_at (hj : 0 < j) (hl : j < m) :
    seats T P Q m n (T^[j] P.hi) = ticket T Q P.hi m j - 1 := by
  have hn : T^[j] P.hi ∉ pool T P.lo n := by
    intro hv
    obtain ⟨i,_,hi,he⟩ := mem_pool.mp hv
    exact h.far i hi.le j hl.le he
  rw [seats,h.high.charge_at hj hl,charge_out hn,zero_add]

theorem SplitPair.external (ht : t ∉ Ioo 0 L) : seats T P Q m n t = 0 := by
  rw [seats,charge_out (mt h.low.interior ht),charge_out (mt h.high.interior ht),add_zero]

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
