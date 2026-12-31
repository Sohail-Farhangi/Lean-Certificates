module

public import PCoeff.EdgePower

/-! # Quantitative integral linear pieces -/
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


def eval (a : Fin k → ℤ) (x : Fin k → ℝ) := ∑ i, (a i:ℝ) * x i

def Bound (n : ℕ) (a : Fin k → ℤ) := ∀ i, |a i| ≤ (n:ℤ)

structure Line (n : ℕ) (F : (Fin k → ℝ) → ℝ) : Prop where
  rep : ∀ x, ∃ a, Bound n a ∧ F x = eval a x
  lip : ∀ x y, |F x - F y| ≤ n * ‖x-y‖
  scale : ∀ t : ℝ, 0 < t → ∀ x, F (t • x) = t * F x

theorem Line.mono (h : Line m F) (he : m ≤ n) : Line n F := by
  refine ⟨fun x ↦ ?_,fun x y ↦ (h.lip x y).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast he) (norm_nonneg _)),h.scale⟩
  obtain ⟨a,ha,hx⟩ := h.rep x
  exact ⟨a,fun i ↦ (ha i).trans (by exact_mod_cast he),hx⟩

theorem zero_line (k : ℕ) : Line 0 (fun _ : Fin k → ℝ ↦ 0) :=
  ⟨fun _ ↦ ⟨0,by simp [Bound],by simp [eval]⟩,by simp,by simp⟩

theorem coord (i : Fin k) : Line 1 (fun x ↦ x i) := by
  refine ⟨fun x ↦ ⟨Pi.single i 1,?_,?_⟩,fun x y ↦ ?_,by simp⟩
  · intro j; by_cases he : j = i <;> simp [he]
  · simp [eval,Pi.single_apply]
  simpa [Real.norm_eq_abs] using norm_le_pi_norm (x-y) i

end Pencil

end PMix.Fixed
