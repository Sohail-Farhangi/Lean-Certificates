module

public import PCoeff.WakeBin

/-! # Two opposite grid choices from an arbitrary visit time -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed









namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]


theorem grid (hτ : 0 < τ) (ht : 3*τ ≤ t) (hN : 3*t < N*τ) (hr : r ∈ Icc 0 t) :
    (∃ j : Fin N, 2*t-r-j.val*τ ∈ Icc (2*τ) (3*τ)) ∧
    (∃ j : Fin N, 2*t-r-j.val*τ ∈ Icc (-(3*τ)) (-(2*τ))) := by
  obtain ⟨j,hj,hj'⟩ := time_bin hτ hN
    (r:=2*t-r-2*τ) ⟨by linarith only [ht,hr.2,hτ],by linarith only [ht,hr.1,hτ]⟩
  obtain ⟨l,hl,hl'⟩ := time_bin hτ hN
    (r:=2*t-r+3*τ) ⟨by linarith only [ht,hr.2,hτ],by linarith only [ht,hr.1]⟩
  exact ⟨⟨j,by constructor <;> linarith only [hj,hj']⟩,
    ⟨l,by constructor <;> linarith only [hl,hl']⟩⟩

theorem grid_lt (hτ : 0 < τ) (j : Fin N) : 0 ≤ (j.val:ℝ)*τ ∧ (j.val:ℝ)*τ < N*τ :=
  ⟨by positivity,mul_lt_mul_of_pos_right (by exact_mod_cast j.isLt) hτ⟩

theorem reach (hτ : 0 < τ) (ht : 3*τ ≤ t) (hN : 3*t < N*τ) (hr : r ∈ Icc 0 t)
    (g : ℝ) :
    (∃ j : Fin N, (2*t-r-j.val*τ)*g ∈ Icc (2*(τ*|g|)) (3*(τ*|g|))) ∧
    (∃ j : Fin N, (2*t-r-j.val*τ)*g ∈ Icc (-(3*(τ*|g|))) (-(2*(τ*|g|)))) := by
  obtain ⟨⟨j,ha,hb⟩,⟨l,hc,hd⟩⟩ := grid hτ ht hN hr
  rcases le_total 0 g with h|h
  · rw [abs_of_nonneg h]
    refine ⟨⟨j,?_⟩,⟨l,?_⟩⟩
    · constructor <;> linarith only [mul_le_mul_of_nonneg_right ha h,
        mul_le_mul_of_nonneg_right hb h]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right hc h,
      mul_le_mul_of_nonneg_right hd h]
  rw [abs_of_nonpos h]
  refine ⟨⟨l,?_⟩,⟨j,?_⟩⟩
  · constructor <;> linarith only [mul_le_mul_of_nonpos_right hc h,
      mul_le_mul_of_nonpos_right hd h]
  constructor <;> linarith only [mul_le_mul_of_nonpos_right ha h,
    mul_le_mul_of_nonpos_right hb h]

end Wake
end Riding
end Defect
end PMix.Fixed
