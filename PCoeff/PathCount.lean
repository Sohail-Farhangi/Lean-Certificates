module

public import PCoeff.JetTrack

/-! # Recording entries into a distinguished column by the coefficient of its width -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


def flag (β : Bool) (l i : Fin k) : ℝ := if β ∧ i = l then 1 else 0

def Count (x : Fin k → ℝ) (l : Fin k) (β : Bool) (i j : Fin k) (s c : ℝ) : Prop :=
  ∃ f, Grid f ∧ x ⬝ᵥ f = s ∧ f l = flag β l j - flag β l i + Keel.sign β*c

theorem Count.zero : Count x l β i i 0 0 :=
  ⟨0,⟨0,by ext; simp [integerRow]⟩,by simp,by simp⟩

theorem Count.join (h : Count x l β i j s c) (h' : Count x l β j o s₁ c₁) :
    Count x l β i o (s+s₁) (c+c₁) := by
  obtain ⟨f,hf,rfl,h₁⟩ := h
  obtain ⟨g,hg,rfl,h₂⟩ := h'
  have hz : Grid (0 : Fin k → ℝ) := ⟨0,by ext; simp [integerRow]⟩
  have hh : Grid (f+g) := by simpa using hf.sub (hz.sub hg)
  exact ⟨f+g,hh,dotProduct_add ..,by rw [Pi.add_apply,h₁,h₂]; ring⟩

theorem Count.unique (hx : Independent x)
    (h : Count x l β i j s c) (h' : Count x l β i j s c₁) : c = c₁ := by
  obtain ⟨f,hf,rfl,h₁⟩ := h
  obtain ⟨g,hg,he,h₂⟩ := h'
  have ht := read_grid hx hg hf he
  subst g
  cases β <;> simp only [Keel.sign,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂ <;>
    linarith only [h₁,h₂]

theorem mute (hm : Mute x l s) (h : flag β l i = flag β l j) : Count x l β i j s 0 := by
  obtain ⟨f,hf,h₁,h₂⟩ := hm
  exact ⟨f,hf,h₂,by rw [h,h₁]; ring⟩

end PathCost
end Riding
end Defect
end PMix.Fixed
