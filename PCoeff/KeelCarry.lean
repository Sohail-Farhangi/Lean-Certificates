module

public import PCoeff.KeelActive
public import PCoeff.BarrierShrink

/-! # Comparing the entry period with a column at any later induction port -/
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


namespace Keel
variable {l : Fin k} {N : ℕ}

open Prism.Shape Traverse.Region
variable {β : Bool} {A₀ B₀ w₀ : ℝ}


variable {M₀ : List (Arrow (Fin k))} {N₀ : ℕ}

theorem carry (Z : Floor W p x z d P) (hc : Calibrated Z hm K)
    (hd : 0 < d) (hK : 0 < K)
    (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀) (hx : Independent a₀)
    (hf : Grid (height r₀ (undo M₀ f))) (hl : height r₀ (undo M₀ f) l ≠ 0)
    (hs : 0 < |p.jump x ⬝ᵥ f|) (ht : 0 ≤ height p z ⬝ᵥ f)
    (hg : |r₀.jump a₀ l| + |p.jump x ⬝ᵥ f| ≤ a₀ l)
    (hb : height p z ⬝ᵥ f ≤ N * height r₀ (undo M₀ z) l)
    (hn : |r₀.jump a₀ l| + N*|r₀.jump a₀ l| ≤ N₀*|p.jump x ⬝ᵥ f|) :
    error W (r₀.jump a₀ l) (height r₀ (undo M₀ z) l) ≤
      price N N₀ * error W (p.jump x ⬝ᵥ f) (height p z ⬝ᵥ f) := by
  have Z' : Floor W p x (product ℝ M₀ *ᵥ undo M₀ z) d P := by rw [cancel h]; exact Z
  have hc' : Calibrated Z' hm K := by
    revert Z'
    rw [cancel h]
    intro Z'
    exact hc
  obtain ⟨c,hc₀,Z₀,hc₁⟩ := Barrier.shrink Z' hc' h hw hd l
  have he := transport_jump h Z.valid a₀ (undo M₀ f)
  rw [← (h.width_iff.mp hw).2,cancel h,Arc.dual (h.valid Z.valid),dotProduct_comm _ a₀] at he
  exact active Z₀ hc₀ hK hc₁ hx hf he.symm hl hg hs ht hb hn

end Keel
end Riding
end Defect
end PMix.Fixed
