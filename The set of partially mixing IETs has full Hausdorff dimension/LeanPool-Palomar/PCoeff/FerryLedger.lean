module

public import PCoeff.FerryPlace

/-! # The two-point entry counter -/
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


def Ledger (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ) (l : Fin k)
    (β : Bool) (q₁ q₂ : X) (c : ℝ) :=
  ∃ i j u v, Place P p x z q₁ i u ∧ Place P p x z q₂ j v ∧ Count x l β i j (v-u) c

theorem Place.equal (ha : Place P p x z q i u) (hb : Place P p x z q j v)
    (Z : Floor W p x z d P) : i = j ∧ u = v := by
  obtain ⟨hu,y,hy,rfl⟩ := ha
  obtain ⟨hv,b,hb,he⟩ := hb
  exact (coords Z hu hv hy hb he).imp_right And.left

theorem Ledger.read (hc : Ledger P p x z l β q₁ q₂ c)
    (Z : Floor W p x z d P) (ha : Place P p x z q₁ i u) (hb : Place P p x z q₂ j v) :
    Count x l β i j (v-u) c := by
  obtain ⟨m,o,a,b,hm,ho,h⟩ := hc
  obtain ⟨rfl,rfl⟩ := hm.equal ha Z
  obtain ⟨rfl,rfl⟩ := ho.equal hb Z
  exact h

end Ferry
end Riding
end Defect
end PMix.Fixed
