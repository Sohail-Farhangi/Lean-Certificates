module

public import PCoeff.ChimeJoin
public import PCoeff.ChimeSame

/-! # Uniqueness of return at a fixed entry count -/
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


theorem Run.unique (Z : Floor W p x z d P) (hx : Independent x) (hg : |p.jump x i| ≤ x i)
    (hp : Keel.Facing β (L p x i) (R p x i))
    (hv : v ∈ Ico 0 (x i)) (hw : w₁ ∈ Ico 0 (x i))
    (hv' : v ∈ Ico a (a+|p.jump x i|)) (hw' : w₁ ∈ Ico a (a+|p.jump x i|))
    (h : Run W P p x i β u v r c) (h' : Run W P p x i β u w₁ t c) :
    v = w₁ ∧ r = t := by
  rcases le_total r t with hh|hh
  · have h₁ := h.reverse.join h'
    rw [neg_add_cancel] at h₁
    obtain ⟨h₂,h₃⟩ := Chime.same Z hx hg hp hv hw (by linarith only [hh]) hv' hw' h₁
    exact ⟨h₂,by linarith only [h₃]⟩
  have h₁ := h'.reverse.join h
  rw [neg_add_cancel] at h₁
  obtain ⟨h₂,h₃⟩ := Chime.same Z hx hg hp hw hv (by linarith only [hh]) hw' hv' h₁
  exact ⟨h₂.symm,by linarith only [h₃]⟩

end Chime
end Riding
end Defect
end PMix.Fixed
