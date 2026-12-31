module

public import PCoeff.FerryPlace

/-! # Testing a pair of endpoints in either system of coordinates -/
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


def Slide (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ) (l : Fin k) (s : ℝ)
    (q₁ q₂ : X) :=
  ∃ i j u v, Place P p x z q₁ i u ∧ Place P p x z q₂ j v ∧
    (i = l ↔ j = l) ∧ Mute x l (v-u-s)

omit [MeasurableSpace X] in
theorem self (hu : Place P p x z q₁ i u) (hv : Place P p x z q₂ i (u+s)) (l : Fin k) :
    Slide P p x z l s q₁ q₂ :=
  ⟨i,i,u,u+s,hu,hv,Iff.rfl,by rw [add_sub_cancel_left,sub_self]; exact Mute.zero⟩

theorem onward (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (hl : l ∉ itinerary J j) (hu : Place P p x z q₁ l u)
    (hv : Place P p x z q₂ l (u+s)) :
    Slide P r₀ a₀ (undo J z) j s q₁ q₂ := by
  obtain ⟨i,a,hi,hi',ha⟩ := later Z h hw hl hu
  obtain ⟨o,b,ho,ho',hb⟩ := later Z h hw hl hv
  exact ⟨i,o,a,b,hi,ho,iff_of_false hi' ho',
    by rw [show b-a-s = (u-a)-(u+s-b) by ring]; exact ha.sub hb⟩

end Ferry
end Riding
end Defect
end PMix.Fixed
