module

public import PCoeff.FerryMute
public import PCoeff.FerryPlacement

/-! # Changes of floor coordinates and silent offsets -/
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


namespace Ferry
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}


def Place (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ) (q : X) (i : Fin k) (u : ℝ) :=
  u ∈ Ico 0 (x i) ∧ ∃ y ∈ Ico 0 (height p z i), q = P (L p x i+u) y

theorem later (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (hl : l ∉ itinerary J j) (hq : Place P p x z q l u) :
    ∃ i v, Place P r₀ a₀ (undo J z) q i v ∧ i ≠ j ∧ Mute a₀ j (u-v) := by
  obtain ⟨hu,y,hy,rfl⟩ := hq
  obtain ⟨i,B,C,v,he,hv,hu'⟩ := placement h Z.valid hw hu
  have hm := mute h Z.valid hw he hl
  obtain ⟨hf,_⟩ := locate h Z.valid hw he hv
  have hi : i ≠ j := by
    rintro rfl
    exact hl (by rw [he]; simp)
  refine ⟨i,v,⟨hv,Edge.cost (height p z) B+y,?_,?_⟩,hi,?_⟩
  · rw [← Traverse.cost_label h Z.valid z i,he,Edge.cost_add,
      show l::C = [l]++C by rfl,Edge.cost_add,Edge.cost_one]
    exact ⟨add_nonneg (Edge.cost_nn Z.high _) hy.1,
      by linarith only [hy.2,Edge.cost_nn Z.high C]⟩
  · rw [Riding.climb Z hf,hu']
  rwa [hu',add_sub_cancel_left]

end Ferry
end Riding
end Defect
end PMix.Fixed
