module

public import PCoeff.SprayRemnant

/-! # A sufficient tower criterion for reducing to a primitive comparison -/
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


def Thin (p : Rows (Fin k)) (x z : Fin k → ℝ) (l : Fin k) (r b : ℝ) :=
  ∃ (M : List (Arrow (Fin k))) (q : Rows (Fin k)) (y : Fin k → ℝ), Walk p M q ∧ Widths M x y ∧
    remnant M y (height p z) l (r/2) ≤ b

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem paid (Z : Floor W p x z d P) (hc : Calibrated Z hm K) (hd : 0 < d)
    (ht : Thin p x z l r b)
    (hA : MeasurableSet A) (hh : ∀ q ∈ A, Avoid W P p x z l r q) :
    K * μ.real A ≤ b := by
  obtain ⟨M,q,y,h,hw,hb⟩ := ht
  have he : Floor W p x (product ℝ M *ᵥ undo M z) d P := by rw [cancel h]; exact Z
  have hc' : Calibrated he hm K := by
    revert he
    rw [cancel h]
    intro _
    exact hc
  obtain ⟨_,_,_,hg⟩ := Barrier.shrink he hc' h hw hd l
  refine (remnant_bound Z h hw hg hA ?_).trans hb
  rwa [show 2*(r/2) = r by ring]

end Spray
end Riding
end Defect
end PMix.Fixed
