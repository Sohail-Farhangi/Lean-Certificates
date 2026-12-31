module

public import PCoeff.ChimeTransfer
public import PCoeff.PathTurns

/-! # The upper and lower orientations give a single prescribed entry count -/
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


theorem signedTurns (Z : Floor W p x z d P) (i : Fin k) (β : Bool) (j₁ : ℤ) :
    Count x i β i i (j₁*p.jump x i) 0 := by
  rcases le_total 0 j₁ with h|h
  · rw [show (j₁:ℝ) = (j₁.toNat:ℝ) by norm_cast; omega]
    exact turns Z i β _
  obtain ⟨g,hg,he,hh⟩ := turns Z i β (-j₁).toNat
  have hm : g i = 0 := by simpa using hh
  have h₀ : Grid (0 : Fin k → ℝ) := ⟨0,by ext; simp [integerRow]⟩
  refine ⟨0-g,h₀.sub hg,?_,?_⟩
  · rw [dotProduct_sub,dotProduct_zero,he,show (j₁:ℝ) = -((-j₁).toNat:ℝ) by norm_cast; omega]
    ring
  simp [hm]

theorem entry (Z : Floor W p x z d P) (hf : Grid f) (hs : x ⬝ᵥ f = s)
    (i : Fin k) (β : Bool) (j₁ : ℤ) :
    Count x i β i i (s+j₁*p.jump x i) (Keel.sign β*f i) := by
  have he : Count x i β i i s (Keel.sign β*f i) := by
    exact ⟨f,hf,hs,by cases β <;> simp [Keel.sign]⟩
  simpa only [add_zero] using he.join (signedTurns Z i β j₁)

end Chime
end Riding
end Defect
end PMix.Fixed
