module

public import PCoeff.SeaCrestPrice

/-! # Short sums and cutting a row path at a specified step -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}


def Apart (z : Fin k → ℝ) (τ : ℝ) :=
  ∀ W : List (Fin k), W ≠ [] → W.length ≤ 2*k → τ < |spanLen W z|

def High (z : Fin k → ℝ) (A b : ℝ) (W : List (Fin k)) :=
  ∀ U V, U ≠ [] → W = U++V → b ≤ A + spanLen U z

theorem High.head (hh : High z A b (i::W)) : b ≤ A + z i := by
  simpa [spanLen] using hh [i] W (by simp) rfl

theorem High.low (hh : High z A b W) (ha : a < b) : Crest.low z (a-A) W := by
  intro V i B he
  have ht := hh (V++[i]) B (by simp) (by simpa using he)
  linarith

theorem cut (h : Path d₀ i (U++j::V) l) :
    Path d₀ i U j ∧ ∃ o, d₀ j o ∧ Path d₀ o V l := by
  induction U generalizing i with
  | nil =>
    obtain ⟨rfl,a,ha,h'⟩ := h.out
    exact ⟨.stop _,_,ha,h'⟩
  | cons m U ih =>
    obtain ⟨rfl,a,ha,h'⟩ := h.out
    have hh := ih h'
    exact ⟨.step ha hh.1,hh.2⟩

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
