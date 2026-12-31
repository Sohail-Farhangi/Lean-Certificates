module

public import PCoeff.WakeMatch

/-! # Distances needed for all testing pairs on one horizontal line -/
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


def radius (N : ℕ) (a b g h τ : ℝ) :=
  buffer g h τ + N*|a| + |b|

theorem margins (he : 0 ≤ e) (hu : room c (e+N*|a|+|b|) u) :
    u ∈ Ico 0 c ∧ u+b ∈ Ico 0 c ∧ suite c e u a b N := by
  refine ⟨hu.mem (by positivity),(hu.shift (a:=b) (e':=0) ?_).mem le_rfl,?_⟩
  · linarith only [he,show (0:ℝ) ≤ N*|a| by positivity]
  intro m
  have hm : (m.val:ℝ)+1 ≤ N := by exact_mod_cast m.isLt
  have hm' := mul_le_mul_of_nonneg_right hm (abs_nonneg a)
  constructor
  · rw [add_assoc]
    apply hu.shift
    have ht := abs_add_le (m.val*a) b
    rw [abs_mul,Nat.abs_cast] at ht
    linarith only [ht,hm',abs_nonneg a]
  apply hu.shift
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (m.val:ℝ)+1 by positivity)]
  linarith only [hm',abs_nonneg b]

end Wake
end Riding
end Defect
end PMix.Fixed
