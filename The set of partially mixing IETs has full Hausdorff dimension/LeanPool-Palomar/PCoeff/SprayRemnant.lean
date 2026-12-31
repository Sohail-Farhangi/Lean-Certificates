module

public import PCoeff.SprayMidpoint

/-! # Only tower levels far from a visit can be charged -/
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


def remote (z : Fin k → ℝ) (l : Fin k) (r : ℝ) (U : List (Fin k)) :=
  {y ∈ Ico 0 (Edge.cost z U) | ¬ Close z l r U y}

def remnant (M : List (Arrow (Fin k))) (x z : Fin k → ℝ) (l : Fin k) (r : ℝ) :=
  ∑ i, x i * volume.real (remote z l r (itinerary M i))

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem remnant_bound (Z : Floor W p x z d P)
    (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    {Z' : Floor W r₀ a₀ (undo M₀ z) e P} (hc : Calibrated Z' hm K)
    (hA : MeasurableSet A) (hh : ∀ q ∈ A, Avoid W P p x z l (2*r) q) :
    K * μ.real A ≤ remnant M₀ a₀ (height p z) l r := by
  rw [← (W.ver (-r)).measureReal_preimage hA.nullMeasurableSet,
    hc _ (hA.preimage (W.ver _).measurable),remnant]
  apply Finset.sum_le_sum
  intro i _
  let E := Ico 0 (a₀ i) ×ˢ remote (height p z) l r (itinerary M₀ i)
  have he := Traverse.cost_label h Z.valid z i
  have hf : volume E ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_ (Defect.cell Z' hm i).finite_pane
    intro q hq
    refine ⟨hq.1,?_⟩
    change q.2 ∈ Ico 0 (height r₀ (undo M₀ z) i)
    rw [← he]; exact hq.2.1
  have h₁ : (Defect.cell Z' hm i).pull (W.V.move (-r) ⁻¹' A) ⊆ E := by
    rintro ⟨u,y⟩ ⟨⟨hu,hy⟩,hq⟩
    change W.V.move (-r) (P (L r₀ a₀ i+u) y) ∈ A at hq
    refine ⟨hu,by rw [he]; exact hy,?_⟩
    intro hv
    refine midpoint Z h hw (cell_piece hu) ?_ hv
      (hh _ hq)
    rw [← W.V.add,neg_add_cancel,W.V.zero]
  refine (measureReal_mono h₁ hf).trans_eq ?_
  unfold E
  rw [Measure.volume_eq_prod,measureReal_prod_prod]
  simp [measureReal_def,Real.volume_Ico,(Z'.widths i).le]

end Spray
end Riding
end Defect
end PMix.Fixed
