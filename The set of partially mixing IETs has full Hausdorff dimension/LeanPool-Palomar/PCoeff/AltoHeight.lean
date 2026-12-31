module

public import PCoeff.AltoCarry

/-! # A target column is shorter in height than the sampling interval -/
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


namespace Alto
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}


theorem height_le [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) (hc : Calibrated Z hm K) (hk : 0 < K) (ht : 0 ≤ t)
    (hg : 4*|p.jump x l| ≤ x l) (hL : K ≤ 8*(t*|p.jump x l|)) :
    height p z l ≤ 5*t := by
  have ha := area (l:=l) hc measurableSet_Ico Subset.rfl
  rw [Real.volume_real_Ico,sub_zero,max_eq_left (Z.widths l).le] at ha
  have ha' : x l*height p z l ≤ K := by
    rw [← ha]
    exact mul_le_of_le_one_right hk.le
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  apply le_of_mul_le_mul_left _ (Z.widths l)
  linarith only [ha',hL,mul_le_mul_of_nonneg_left hg ht,
    mul_nonneg (Z.widths l).le ht]

end Alto
end Riding
end Defect
end PMix.Fixed
