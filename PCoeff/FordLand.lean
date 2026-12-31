module

public import PCoeff.FordFirst

/-! # Translations from launch offsets to landing offsets -/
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


namespace Ford
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}

open Glen
variable {D : Set ℝ} {m₂ : ℕ}


def shift (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (c : ℝ) (U : List (Fin k)) :=
  L p x l + p.jump x ⬝ᵥ vector (l::U) - c

def lane (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (D : Set ℝ)
    (c : ℝ) (G : Set ℝ) (U : List (Fin k)) :=
  G ∩ {a | First p x D l U a (c+(a+shift p x l c U))}

def land (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (D : Set ℝ) (c : ℝ) (G : Set ℝ) :=
  ⋃ U : List (Fin k), (· + -(shift p x l c U)) ⁻¹' lane p x l D c G U

theorem mem_land (hp : p.Valid) (hx : ∀ i, 0 < x i) :
    v ∈ land p x l D c G ↔ ∃ a ∈ G, ∃ U, First p x D l U a (c+v) := by
  rw [land,mem_iUnion]
  constructor
  · rintro ⟨U,hU⟩
    have hh := hU.2
    change First p x D l U _ (c+(_ + -_ + _)) at hh
    rw [add_assoc v,neg_add_cancel,add_zero] at hh
    exact ⟨_,hU.1,U,hh⟩
  rintro ⟨a,ha,U,hu⟩
  have hv : v = a+shift p x l c U := by
    unfold shift; linarith only [Edge.endpoint hp hx hu.2.1]
  subst v
  refine ⟨U,?_⟩
  rw [mem_preimage,add_assoc a,add_neg_cancel,add_zero]
  exact ⟨ha,hu⟩

end Ford
end Riding
end Defect
end PMix.Fixed
