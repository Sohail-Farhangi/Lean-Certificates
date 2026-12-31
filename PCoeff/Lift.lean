module

public import PCoeff.Average
public import PCoeff.Truncation

/-! # Lifting a finite relation to a pair of continuous variables -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}

variable {F : ι → Space d → ℝ} {D : ι → ι → ℝ} {a V : ℝ}


def pairs (P : Law ι) (F : ι → Space d → ℝ) (D : ι → ι → ℝ) (x y : Space d) :=
  P.avg (fun i ↦ P.avg fun j ↦ D i j * F i x * F j y)

def marginal (P : Law ι) (F : ι → Space d → ℝ) (x : Space d) := P.avg (fun i ↦ F i x)

structure Lifts (F : ι → Space d → ℝ) (D : ι → ι → ℝ) (R V : ℝ) : Prop where
  cont : ∀ i, Continuous (F i)
  pos : ∀ i x, 0 ≤ F i x
  unit : ∀ i j, D i j ∈ Icc (0:ℝ) 1
  symm : ∀ i j, D i j = D j i
  compact : ∀ i x, F i x ≠ 0 → ‖x‖+1 ≤ R
  partners : ∀ x, ∃ U : Set (Space d), MeasurableSet U ∧ volume U ≠ ⊤ ∧ volume.real U ≤ V ∧
    ∀ i j y, D i j ≠ 0 → F i x ≠ 0 → F j y ≠ 0 → y ∈ U

namespace Lifts
variable (L : Lifts F D R V) (P : Law ι)
include L

omit [Fintype ι] in
theorem integrable (i : ι) : Integrable (F i) volume :=
  loc_int (L.cont i) R (fun x hx ↦ by by_contra he; linarith [L.compact i x he])

omit L in
theorem choose {x y : Space d} (h : pairs P F D x y ≠ 0) :
    ∃ i j, D i j ≠ 0 ∧ F i x ≠ 0 ∧ F j y ≠ 0 := by
  by_contra! hn
  have he (i j : ι) : D i j * F i x * F j y = 0 := by
    by_cases hd : D i j = 0
    · simp [hd]
    by_cases hi : F i x = 0
    · simp [hi]
    rw [hn i j hd hi,mul_zero]
  exact h (by simp [pairs,he])

theorem lifted : PairEstimate (pairs P F D) (marginal P F) R V := by
  constructor
  · unfold Function.uncurry pairs Law.avg
    have hc := L.cont
    fun_prop
  · exact P.avg_cont L.cont
  · exact fun x y ↦ P.pos fun i ↦ P.pos fun j ↦
      mul_nonneg (mul_nonneg (L.unit i j).1 (L.pos i x)) (L.pos j y)
  · intro x y
    unfold pairs
    rw [P.swap P (fun i j ↦ D i j * F i x * F j y)]
    apply congrArg P.avg
    funext j
    apply congrArg P.avg
    funext i
    rw [L.symm,mul_right_comm]
  · intro x y
    unfold pairs marginal
    rw [← P.right]
    apply P.mono
    intro i
    rw [← P.left]
    exact P.mono fun j ↦ mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (L.pos _ _) (L.unit i j).2) (L.pos _ _)
  · intro x y h
    obtain ⟨i,_,_,hi,_⟩ := choose P h
    exact L.compact i x hi
  intro x
  obtain ⟨U,hU,hf,hV,h⟩ := L.partners x
  refine ⟨U,hU,hf,hV,?_⟩
  intro y hy
  obtain ⟨i,j,hd,hi,hj⟩ := choose P hy
  exact h i j y hd hi hj

end Lifts

end Radial

end PMix.Fixed
