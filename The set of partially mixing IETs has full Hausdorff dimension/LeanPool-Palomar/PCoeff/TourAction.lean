module

public import PCoeff.OrderMarks
public import PCoeff.FlagLinear

/-! # The matrix of a run with one winner -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}


theorem run_other (s : Side) (hi : i ≠ a) (A : List (Fin k)) (x : Fin k → ℝ) :
    (product ℝ (arrows s a A) *ᵥ x) i = x i := by
  induction A with
  | nil => simp [arrows,product]
  | cons j L ih =>
    let e : Arrow (Fin k) := ⟨s,a,j⟩
    rw [show product ℝ (arrows s a (j::L)) = e.matrix ℝ * product ℝ (arrows s a L) from rfl,
      ← mulVec_mulVec,e.mul_other _ hi,ih]

theorem run_self (s : Side) (ha : a ∉ A) (x : Fin k → ℝ) :
    (product ℝ (arrows s a A) *ᵥ x) a = x a + spanLen A x := by
  induction A with
  | nil => simp [arrows,product,spanLen]
  | cons j L ih =>
    let e : Arrow (Fin k) := ⟨s,a,j⟩
    have hn : a ≠ j ∧ a ∉ L := by simpa using ha
    change ((e.matrix ℝ * product ℝ (arrows s a L)) *ᵥ x) e.winner = _
    rw [← mulVec_mulVec,e.mul_winner]
    change (product ℝ (arrows s a L) *ᵥ x) a + (product ℝ (arrows s a L) *ᵥ x) j = _
    rw [ih hn.2,run_other _ hn.1.symm]
    simp [spanLen,add_comm,add_left_comm]

def atom (a : Fin k) : Fin k → ℝ := fun i ↦ if i = a then 1 else 0

theorem run_apply (s : Side) (ha : a ∉ A) (x : Fin k → ℝ) :
    product ℝ (arrows s a A) *ᵥ x = x + spanLen A x • atom a := by
  ext i
  by_cases hi : i = a
  · subst i; simp [run_self s ha,atom]
  simp [run_other s hi,atom,hi]

end Order

end PMix.Fixed
