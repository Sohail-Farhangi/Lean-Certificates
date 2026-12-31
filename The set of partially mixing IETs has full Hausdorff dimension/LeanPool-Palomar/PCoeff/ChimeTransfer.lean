module

public import PCoeff.ChimeEcho

/-! # The reduced displacement commutes with return segments at clean endpoints -/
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


namespace Chime
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}


theorem Echo.transfer (hu : Echo W P p x i s t u) (hv : Echo W P p x i s t v)
    (hr : W.V.move r (P (L p x i+u) 0) = P (L p x i+v) 0) :
    W.V.move r (P (L p x i+(u+s)) 0) = P (L p x i+(v+s)) 0 := by
  unfold Echo at hu hv
  rw [← hv,← hu,← W.V.add,add_comm,W.V.add,hr]

def Run (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (β : Bool) (u v r c : ℝ) :=
  W.V.move r (P (L p x i+u) 0) = P (L p x i+v) 0 ∧ Count x i β i i (v-u) c

theorem Run.transfer (h : Run W P p x i β u v r c)
    (hu : Echo W P p x i s t u) (hv : Echo W P p x i s t v) :
    Run W P p x i β (u+s) (v+s) r c := by
  exact ⟨hu.transfer hv h.1,by rw [show v+s-(u+s) = v-u by ring]; exact h.2⟩

end Chime
end Riding
end Defect
end PMix.Fixed
