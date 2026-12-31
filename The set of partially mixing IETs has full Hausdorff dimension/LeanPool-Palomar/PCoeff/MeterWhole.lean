module

public import PCoeff.MeterTimed

/-! # A visit after one circulation time needs a fresh entrance -/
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


namespace Meter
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


theorem whole (hc : Count x l β i j s c) (h₀ : 0 ≤ c) (h₁ : c < 1) : c = 0 := by
  obtain ⟨_,⟨a,rfl⟩,_,he⟩ := hc
  have int (m : Fin k) : ∃ n : ℤ, flag β l m = n := by
    unfold flag
    split
    · exact ⟨1,by simp⟩
    exact ⟨0,by simp⟩
  obtain ⟨m,hm⟩ := int i
  obtain ⟨n,hn⟩ := int j
  have hi : ∃ b : ℤ, c = b := by
    rw [hm,hn] at he
    change (a l : ℝ) = _ at he
    cases β
    · exact ⟨a l-(n-m),by simp [Keel.sign] at he; push_cast; linarith only [he]⟩
    exact ⟨n-m-a l,by simp [Keel.sign] at he; push_cast; linarith only [he]⟩
  obtain ⟨b,rfl⟩ := hi
  have ha : 0 ≤ b := by exact_mod_cast h₀
  have hb : b < 1 := by exact_mod_cast h₁
  rw [show b = 0 by omega,Int.cast_zero]

end Meter
end Riding
end Defect
end PMix.Fixed
