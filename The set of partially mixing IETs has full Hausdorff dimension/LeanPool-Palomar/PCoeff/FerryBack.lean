module

public import PCoeff.FerrySlide

/-! # Shifting points on the same later floor in earlier coordinates -/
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


theorem back (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (hu : u ∈ Ico 0 (a₀ j)) (hv : u+s ∈ Ico 0 (a₀ j))
    (hy : y ∈ Ico 0 (height r₀ (undo J z) j)) (l : Fin k) :
    Slide P p x z l s (P (L r₀ a₀ j+u) y) (P (L r₀ a₀ j+(u+s)) y) := by
  rw [← Traverse.cost_label h Z.valid z j] at hy
  obtain ⟨B,i,C,he,hb⟩ := Glen.phase _ hy
  have ha (v) (hv : v ∈ Ico 0 (a₀ j)) :
      Place P p x z (P (L r₀ a₀ j+v) y) i (v+a₀ ⬝ᵥ anchor p r₀ J i j B) := by
    obtain ⟨hf,hh⟩ := locate h Z.valid hw he hv
    exact ⟨hh,_,hb,by rw [← Riding.climb Z hf,add_sub_cancel]⟩
  refine Ferry.self (ha u hu) ?_ l
  rw [add_right_comm u (a₀ ⬝ᵥ anchor p r₀ J i j B) s]
  exact ha _ hv

end Ferry
end Riding
end Defect
end PMix.Fixed
