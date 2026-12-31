module

public import PCoeff.DeckPack

/-! # Reading a chronological word of packet symbols -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Pack
variable (D : Pack G C ρ n ι η)

def depth : List (ι ⊕ η) → ℕ
  | [] => 0
  | i :: w => (D.item i).len + depth w

def join : ∀ w : List (ι ⊕ η), Word α (D.depth w)
  | [] => Fin.elim0
  | i :: w => Fin.append (D.item i).word (join w)

def unwrap (w : List (ι ⊕ η)) := w.flatMap (fun i ↦ List.ofFn (D.item i).word)

theorem join_list (w : List (ι ⊕ η)) : List.ofFn (D.join w) = D.unwrap w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    refine (List.ofFn_fin_append (D.item i).word (D.join w)).trans ?_
    rw [ih]
    rfl

theorem length (w : List (ι ⊕ η)) : (D.unwrap w).length = D.depth w := by
  rw [← D.join_list,List.length_ofFn]

theorem depth_count (w : List (ι ⊕ η)) :
    n * Boost.count w ≤ D.depth w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    cases i with
    | inl i => exact ih.trans (Nat.le_add_left _ _)
    | inr i =>
      rw [Boost.count,Nat.mul_succ,add_comm]
      exact Nat.add_le_add_left ih _

end Pack

end Deck

end PMix.Fixed
