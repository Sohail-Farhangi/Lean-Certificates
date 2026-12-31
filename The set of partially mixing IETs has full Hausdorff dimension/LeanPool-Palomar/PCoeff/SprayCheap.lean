module

public import PCoeff.SprayStack
public import PCoeff.SprayThin

/-! # Any surviving cut has an expensive tower with a long gap -/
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


namespace Spray
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake Prism.Shape Traverse.Region Return
variable {J D n₁ : ℕ} {M₀ : List (Arrow (Fin k))}


theorem Dense.clear (hh : Dense z l r U) : remote z l r U = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun y hy ↦ hy.2 (hh y hy.1)

theorem cheap (h : Walk p M₀ r₀) (hp : p.Valid) (hw : Widths M₀ x a₀)
    (hz : ∀ i, 0 < height p z i) (hb : 0 ≤ b)
    (hc : ∀ i, b < a₀ i * height r₀ (undo M₀ z) i →
      Dense (height p z) l (r/2) (itinerary M₀ i)) :
    Thin p x z l r (k*b) := by
  refine ⟨_,_,_,h,hw,?_⟩
  rw [remnant,show (k:ℝ)*b = ∑ _ : Fin k, b by simp [nsmul_eq_mul]]
  apply Finset.sum_le_sum
  intro i _
  by_cases hl : b < a₀ i * height r₀ (undo M₀ z) i
  · rw [(hc i hl).clear,measureReal_empty,mul_zero]; exact hb
  rw [← Traverse.cost_label h hp] at hl
  exact (mul_le_mul_of_nonneg_left (bound hz ..) ((h.width_iff.mp hw).1 i).le).trans
    (le_of_not_gt hl)

theorem quick (h : Walk p M₀ r₀) (hp : p.Valid) (hw : Widths M₀ x a₀)
    (hz : ∀ i, 0 < height p z i) (hb : 0 ≤ b)
    (hc : ∀ i, b < a₀ i * height r₀ (undo M₀ z) i →
      l ∈ itinerary M₀ i ∧ height r₀ (undo M₀ z) i ≤ r/2) :
    Thin p x z l r (k*b) := by
  apply cheap h hp hw hz hb
  intro i hi
  exact dense_of_short hz (hc i hi).1 ((Traverse.cost_label h hp _ _).trans_le (hc i hi).2)

end Spray
end Riding
end Defect
end PMix.Fixed
