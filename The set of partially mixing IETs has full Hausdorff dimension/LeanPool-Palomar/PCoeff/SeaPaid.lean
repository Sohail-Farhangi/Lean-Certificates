module

public import PCoeff.SeaMove

/-! # A lower integral bound without measuring the test subsets -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}


theorem paid {F : Set (ℝ × ℝ)} (hf : MeasurableSet F) (ht : volume F ≠ ∞)
    (hd : MeasurableSet D) (hb : 0 ≤ b)
    (h : ∀ u ∈ D, b ≤ volume.real {r | (u,r) ∈ F}) :
    volume.real D * b ≤ volume.real F := by
  have he : ENNReal.ofReal b * volume D ≤ volume F := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
      Measure.prod_apply hf,← lintegral_indicator_const hd]
    apply lintegral_mono
    intro u
    by_cases hu : u ∈ D
    · rw [indicator_of_mem hu]
      exact (ENNReal.ofReal_le_ofReal (h u hu)).trans ENNReal.ofReal_toReal_le
    rw [indicator_of_notMem hu]
    exact bot_le
  rw [mul_comm]
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb]
    using ENNReal.toReal_mono ht he

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem finite_pull (B : Box W) (A : Set X) : volume (B.pull A) ≠ ∞ := by
  refine measure_ne_top_of_subset inter_subset_left ?_
  rw [Box.pane,Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_Ico_lt_top.ne measure_Ico_lt_top.ne

end Sea
end Riding
end Defect
end PMix.Fixed
