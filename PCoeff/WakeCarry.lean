module

public import PCoeff.WakeActive

/-! # Carrying the sampled estimate back through an arbitrary finite induction -/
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



open Prism.Shape Traverse.Region Return
variable {M₀ : List (Arrow (Fin k))} {J D n₁ : ℕ}

theorem carry (Z : Floor W p x z d P) (hc : Calibrated Z hm K)
    (hd : 0 < d) (hK : 0 < K)
    (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀) (hx : Independent a₀)
    (hf : Grid (height r₀ (undo M₀ f))) (hl : height r₀ (undo M₀ f) l ≠ 0)
    (hg : |r₀.jump a₀ l| ≤ a₀ l) (hs : |p.jump x ⬝ᵥ f| ≤ a₀ l)
    (hr : Fit k J D n₁ (a₀ l) (r₀.jump a₀ l) (height r₀ (undo M₀ z) l)
      |p.jump x ⬝ᵥ f| (height p z ⬝ᵥ f) τ) :
    error W (n₁*r₀.jump a₀ l) (n₁*height r₀ (undo M₀ z) l) ≤
      charge J D * error W (p.jump x ⬝ᵥ f) (height p z ⬝ᵥ f) := by
  have Z' : Floor W p x (product ℝ M₀ *ᵥ undo M₀ z) d P := by rw [cancel h]; exact Z
  have hc' : Calibrated Z' hm K := by
    revert Z'
    rw [cancel h]
    intro Z'
    exact hc
  obtain ⟨c,hc₀,Z₀,hc₁⟩ := Barrier.shrink Z' hc' h hw hd l
  have he := transport_jump h Z.valid a₀ (undo M₀ f)
  rw [← (h.width_iff.mp hw).2,cancel h,Arc.dual (h.valid Z.valid),dotProduct_comm _ a₀] at he
  exact active Z₀ hc₀ hK hc₁ hx hf he.symm hl hg hs hr

end Wake
end Riding
end Defect
end PMix.Fixed
