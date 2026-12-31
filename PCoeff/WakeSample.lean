module

public import PCoeff.WakeTurn

/-! # A forced visit reaches a safe interior on the finite grid -/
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


theorem sample (Z : Floor W p x z d P) (hτ : 0 < τ) (ht : 3*τ ≤ t)
    (hN : 3*t < N*τ) (hh : 0 ≤ e)
    (he : e+|p.jump x i| ≤ 2*(τ/height p z i*|p.jump x i|))
    (hw : 10*(τ/height p z i*|p.jump x i|) < x i)
    (ha : ¬ Avoid W P p x z i t q) :
    ∃ j : Fin N, ∃ u y, room (x i) e u ∧ y ∈ Ico 0 (height p z i) ∧
      W.V.move (2*t-j.val*τ) q = P (L p x i+u) y := by
  unfold Avoid at ha
  push Not at ha
  obtain ⟨u,hu,y,hy,r,hr,hr'⟩ := ha
  obtain ⟨j,n,h₁,h₂⟩ := turn hτ ht hN hr hu hy he hw
  refine ⟨j,_,_,h₁,h₂,?_⟩
  rw [← land Z hu (h₁.mem hh),← hr',← W.V.add]
  rw [show r+(2*t-r-j.val*τ) = 2*t-j.val*τ by ring]

end Wake
end Riding
end Defect
end PMix.Fixed
