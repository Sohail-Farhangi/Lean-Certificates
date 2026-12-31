module

public import PCoeff.InkCount

/-! # The two positive steps straddle the negative one -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


def Beside (U : List (Fin k)) (i w j : Fin k) : Prop :=
  ∃ A B, U = A ++ w :: B ∧ i ∈ A ∧ j ∈ B

theorem unit_pos (hn : (A ++ w :: B).Nodup) (hi : i ∈ A ++ w :: B) :
    position (A ++ w :: B) (Pi.single i 1) w = if i ∈ A then 1 else 0 := by
  have hw : w ∉ A := fun h ↦ hn.disjoint h List.mem_cons_self
  by_cases hh : i ∈ A
  · have g := order_pair _ hn hi (show w ∈ A ++ w :: B by simp)
    rw [position_in _ _ hh,pos_other _ hw,add_zero,ite_eq_right (show i ≠ w by
      exact fun e ↦ hw (e ▸ hh))] at g
    rwa [ite_eq_left hh]
  rw [ite_eq_right hh,position_at _ _ hw]
  have hz : (A.map (Pi.single i (1:ℝ))).sum = 0 := by
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact Pi.single_eq_of_ne (show j ≠ i from fun e ↦ hh (e ▸ hj)) _
  exact hz

end Ink

end Hinge

end Prism
end PMix.Fixed
