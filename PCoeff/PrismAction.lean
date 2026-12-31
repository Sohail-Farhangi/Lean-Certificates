module

public import PCoeff.PrismNet
public import PCoeff.PrismTwist
public import PCoeff.PrismIncident

/-! # Binary endpoint systems are preserved by Rauzy arrows -/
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

namespace Pairs

variable {e : Arrow (Fin k)}

theorem move_twice (h : e.winner ≠ e.loser) (x : Fin k → Bit) :
    move e (move e x) = x := by
  funext i
  by_cases hi : i = e.loser <;> simp [move,hi,h,add_assoc,cancel_bit]

theorem test_move (e : Arrow (Fin k)) (F : Fin k → V k) (y : V k) (i : Fin k) :
    move e F i ⬝ᵥ y = move e (fun j ↦ F j ⬝ᵥ y) i := by
  unfold move
  split <;> simp [add_dotProduct]

theorem Reads.move_at {f : Fin k → ℝ} {g : Fin k → Bit}
    (h : ∀ i, Reads (f i) (g i)) (e : Arrow (Fin k)) (i : Fin k) :
    Reads (move e f i) (move e g i) := by
  unfold move
  split
  · exact (h i).plus (h _)
  exact h i

namespace Net
variable (N : Net p)

def advance (hp : p.Valid) (h : Step p e q) : Net q where
  wire := move e N.wire
  links i := by
    unfold move
    split
    next hi =>
      subst i
      apply ends (N.links _) (N.links _)
      rw [dotProduct_comm]
      exact (N.metric _ _).unique (odd_step hp h)
    exact N.links i
  lift x := by
    obtain ⟨y,hy⟩ := N.lift (move e x)
    exact ⟨y,fun i ↦ by rw [test_move,show (fun j ↦ N.wire j ⬝ᵥ y) = move e x from
      funext hy,move_twice h.1]⟩
  vanish y hy := by
    apply N.vanish
    have ht : move e (fun i ↦ N.wire i ⬝ᵥ y) = 0 :=
      funext fun i ↦ (test_move e N.wire y i).symm.trans (hy i)
    intro i
    have he := congrFun (congrArg (move e) ht) i
    rw [move_twice h.1] at he
    exact he.trans (by simp [move])
  metric i j := by
    rw [form_move h hp,dotProduct_comm,test_move]
    apply Reads.move_at
    intro a
    rw [dotProduct_comm,test_move]
    exact Reads.move_at (fun b ↦ N.metric b a) e i

end Net

end Pairs
end Prism
end PMix.Fixed
