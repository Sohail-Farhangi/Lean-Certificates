module

public import PCoeff.SprayDelay

/-! # Bounding the mass of any measurable family which avoids the column -/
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


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem tardy (Z : Floor W p x z d P) (hc : Calibrated Z hm K)
    (hr : 0 ≤ r) (hA : MeasurableSet A) (hh : ∀ q ∈ A, Avoid W P p x z l r q) :
    K*μ.real A ≤ delay p x z l r := by
  rw [hc _ hA,delay]
  apply Finset.sum_le_sum
  intro i _
  let E := slow p x z l r i ×ˢ Ico 0 (height p z i)
  have hf : volume E ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_ (Defect.cell Z hm i).finite_pane
    exact fun q hq ↦ ⟨hq.1.1,hq.2⟩
  have h : (Defect.cell Z hm i).pull A ⊆ E := by
    rintro ⟨u,y⟩ ⟨⟨hu,hy⟩,h⟩
    exact ⟨late Z hr hu hy (hh _ h),hy⟩
  refine (measureReal_mono h hf).trans_eq ?_
  unfold E
  rw [Measure.volume_eq_prod,measureReal_prod_prod]
  simp [measureReal_def,Real.volume_Ico,(Z.high i).le]

end Spray
end Riding
end Defect
end PMix.Fixed
