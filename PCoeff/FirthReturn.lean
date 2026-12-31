module

public import PCoeff.FirthCut

/-! # Going backwards over an exchanged interval -/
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


namespace Firth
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


def ret (p : Rows (Fin k)) (x : Fin k → ℝ) := (Rows.mk p.bottom p.top).iet x

theorem ret_meas (p : Rows (Fin k)) (x : Fin k → ℝ) : Measurable (ret p x) :=
  Order.measurable_iet ..

theorem returned (hp : p.Valid) (hx : ∀ i, 0 < x i) (hu : u ∈ Ico 0 (x i)) :
    p.iet x (L p x i+u) = R p x i+u ∧ ret p x (R p x i+u) = L p x i+u := by
  have h : (Rows.mk p.bottom p.top).Valid :=
    ⟨hp.2.1,hp.1,fun m ↦ ⟨(hp.2.2 m).2,(hp.2.2 m).1⟩⟩
  have hv : R p x i+u ∈ piece p.bottom x i :=
    ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩
  rw [ret,hp.iet_apply hx (cell_piece hu),h.iet_apply hx hv]
  unfold R L
  constructor <;> ring

end Firth
end Riding
end Defect
end PMix.Fixed
