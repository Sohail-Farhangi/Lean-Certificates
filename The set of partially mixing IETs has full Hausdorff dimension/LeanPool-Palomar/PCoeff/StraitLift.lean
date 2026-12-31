module

public import PCoeff.FirthPosition

/-! # Evaluating a displacement at a new width vector -/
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


namespace Strait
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

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}


def Lifted (x f : Fin k → ℝ) (s a : ℝ) :=
  ∃ y, Grid y ∧ x ⬝ᵥ y = s ∧ f ⬝ᵥ y = a

theorem Lifted.unique (h : Lifted x f s a) (hx : Independent x)
    (h' : Lifted x f s b) : a = b := by
  obtain ⟨g,hg,he,rfl⟩ := h
  obtain ⟨w,hw,he',rfl⟩ := h'
  rw [read_grid hx hg hw (he.trans he'.symm)]

theorem Lifted.sub (h : Lifted x f s a) (h' : Lifted x f t b) :
    Lifted x f (s-t) (a-b) := by
  obtain ⟨g,hg,rfl,rfl⟩ := h
  obtain ⟨w,hw,rfl,rfl⟩ := h'
  exact ⟨g-w,hg.sub hw,dotProduct_sub ..,dotProduct_sub ..⟩

theorem Lifted.multiple (h : Lifted x f s a) (m : ℤ) : Lifted x f (m*s) (m*a) := by
  obtain ⟨g,⟨z,rfl⟩,rfl,rfl⟩ := h
  refine ⟨(m:ℝ) • integerRow z,?_,?_,?_⟩
  · exact ⟨m • z,by ext; simp [integerRow]⟩
  · rw [dotProduct_smul,smul_eq_mul]
  rw [dotProduct_smul,smul_eq_mul]

theorem lift_word (hp : p.Valid) (x f : Fin k → ℝ) (U : List (Fin k)) :
    Lifted x f (p.jump x ⬝ᵥ vector U) (p.jump f ⬝ᵥ vector U) :=
  ⟨height p (vector U),grid_height p (vector_grid _),
    by rw [Arc.dual hp,dotProduct_comm],by rw [Arc.dual hp,dotProduct_comm]⟩

end Strait
end Riding
end Defect
end PMix.Fixed
