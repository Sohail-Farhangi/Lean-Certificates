module

public import PCoeff.FerryLedger

/-! # Adding counts along chains of visits -/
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


theorem Ledger.join (hc : Ledger P p x z l β q₁ q₂ c)
    (Z : Floor W p x z d P) (hc' : Ledger P p x z l β q₂ q₃ c₁) :
    Ledger P p x z l β q₁ q₃ (c+c₁) := by
  obtain ⟨i,j,u,v,hi,hj,h⟩ := hc
  obtain ⟨m,o,a,b,hm,ho,h'⟩ := hc'
  obtain ⟨rfl,rfl⟩ := hj.equal hm Z
  refine ⟨i,o,u,b,hi,ho,?_⟩
  rw [show b-u = v-u+(b-v) by ring]
  exact h.join h'

omit [MeasurableSpace X] in
theorem Ledger.flip (hc : Ledger P p x z l β q₁ q₂ c) :
    Ledger P p x z l β q₂ q₁ (-c) := by
  obtain ⟨i,j,u,v,hi,hj,f,hf,he,hc⟩ := hc
  have h₀ : Grid (0 : Fin k → ℝ) := ⟨0,by ext; simp [integerRow]⟩
  refine ⟨j,i,v,u,hj,hi,0-f,h₀.sub hf,?_,?_⟩
  · rw [dotProduct_sub,dotProduct_zero,he]
    ring
  rw [Pi.sub_apply,Pi.zero_apply,hc]
  ring

end Ferry
end Riding
end Defect
end PMix.Fixed
