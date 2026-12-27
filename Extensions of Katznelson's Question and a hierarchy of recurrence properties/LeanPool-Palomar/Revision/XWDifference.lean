module
public import Revision.AYCycles

/-! Difference degree of a sequence with values in an abelian group. Positive integral periods are used throughout. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {G : Type} [AddCommGroup G]

def diff (f : ℤ → G) (h : ℤ) : ℤ → G := fun n => f (n+h) - f n

def FiniteOrder : ℕ → (ℤ → G) → Prop
  | 0, f => ∀ n, f n = f 0
  | d+1, f => ∀ h, FiniteOrder d (diff f h)

def Cycles (f : ℤ → G) := ∃ h : ℤ, 0 < h ∧ Function.Periodic f h

theorem commute (f : ℤ → G) (a b : ℤ) :
    diff (diff f a) b = diff (diff f b) a := by
  ext n
  simp only [diff,add_assoc n,add_comm a b]
  abel

theorem invariant_iff (f : ℤ → G) (h k : ℤ) :
    Function.Periodic (diff f h) k ↔ Function.Periodic (diff f k) h := by
  unfold Function.Periodic
  apply forall_congr'
  intro x
  rw [← sub_eq_zero,← sub_eq_zero (a:=diff f k (x+h))]
  exact iff_of_eq (congrArg (· = 0) (congrFun (commute f h k) x))

omit [AddCommGroup G] in
theorem one (f : ℤ → G) (h : Function.Periodic f 1) (n : ℤ) : f n = f 0 := by
  simpa using h.zsmul n 0


end Katznelson.Lifting.Averaging.Phase
end
