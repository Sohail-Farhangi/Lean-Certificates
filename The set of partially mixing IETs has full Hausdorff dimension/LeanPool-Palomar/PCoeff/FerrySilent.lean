module

public import PCoeff.FerryPartner
public import PCoeff.ChimeEntry

/-! # Turning the slide into a zero entry count -/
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

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}


theorem many (hs : Mute x l s) (j₁ : ℤ) : Mute x l (j₁*s) := by
  have h (n : ℕ) : Mute x l (n*s) := by
    induction n with
    | zero => simpa using (Mute.zero (x:=x) (l:=l))
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul]; exact ih.add hs
  rcases le_total 0 j₁ with ha|ha
  · rw [show (j₁:ℝ) = (j₁.toNat:ℝ) by norm_cast; omega]
    exact h _
  rw [show (j₁:ℝ) = -((-j₁).toNat:ℝ) by norm_cast; omega,neg_mul]
  exact (h _).neg

omit [MeasurableSpace X] in
theorem Slide.silent (h : Slide P p x z l s q₁ q₂) (hs : Mute x l s) (β : Bool) :
    Ledger P p x z l β q₁ q₂ 0 := by
  obtain ⟨i,j,u,v,ha,hb,he,hm⟩ := h
  have hh := hm.add hs
  rw [sub_add_cancel] at hh
  exact ⟨i,j,u,v,ha,hb,PathCost.mute hh (by simp [flag,he])⟩

theorem turn (Z : Floor W p x z d P) (l : Fin k) (j₁ : ℤ) : Mute x l (j₁*p.jump x l) := by
  obtain ⟨f,hf,he,hh⟩ := Chime.signedTurns Z l false j₁
  exact ⟨f,hf,by simpa using hh,he⟩

end Ferry
end Riding
end Defect
end PMix.Fixed
