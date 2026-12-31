module

public import PCoeff.StampInduce
public import PCoeff.StampTravel

/-! # Pointwise support in the terminal section, with no lower bound on its shortest width -/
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

namespace Stamp

open Prism.Hinge.Strand Prism.Hinge.Thread
variable {l : List (Arrow (Fin k))} {p₁ : Rows (Fin k)}


omit [IsFiniteMeasure μ] in
theorem located {Z : Floor W p x (product ℝ l *ᵥ z) d P}
    (h : Walk p l r₀) (hf : Start p) (hw : Widths l x a₀)
    (hr : Room m x (product ℝ l *ᵥ z) d g)
    (he : Edge.Separated p (height p (product ℝ l *ᵥ z)))
    (hj : r₀.jump a₀ i = -s) (hs : 0 < s) (hl : 2*s < a₀ i) (hd : s ≤ d)
    (hp : ∀ j, 0 < height r₀ z j) (ht : ∃ B, r₀.top = B++[i])
    (hc : Calibrated Z hm (height p (product ℝ l *ᵥ z) ⬝ᵥ x)) :
    Seen P (seek W (-s) (height r₀ z i)) (piece r₀.top a₀ i) r₀ a₀ z ∧
    Edge.value p x (product ℝ l *ᵥ z) (pole l i) (-s) =
      (height p (product ℝ l *ᵥ z) ⬝ᵥ x) * μ.real (seek W (-s) (height r₀ z i)) := by
  have ht' := Traverse.cost_label h Z.valid (product ℝ l *ᵥ z) i
  rw [cancel' h] at ht'
  have ha : |-s| ≤ d := by simpa [abs_of_pos hs]
  have ho := origin hr Z ha he (hp i) ht'
  have hv := exact_value hr hc ha he (hp i) ht'
  rw [transported,Traverse.Region.vector_one] at ho hv
  refine ⟨?_,hv⟩
  obtain ⟨B,hB⟩ := ht
  rw [← Prism.Hinge.good_one (h.valid Z.valid) (hf.after h).simple hB hp
    (h.width_iff.mp hw).1 hj hs.le]
  exact travel h Z.valid hf hw hj hs hl (fun j ↦ ((h.width_iff.mp hw).1 j).le)
    (Fabric.narrow Z.toChart hr.pos.le) ho

end Stamp

end Defect

end PMix.Fixed
