module

public import PCoeff.RiaHit
public import PCoeff.SoundInitial
public import PCoeff.FjordLimit

/-! # A first-column ledger with an interior terminal point -/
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


namespace Weir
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

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}

open Ria Fjord


def BeamAt (W : Axes μ) (P : ℝ → ℝ → X)
    (p : Rows (Fin k)) (x z : Fin k → ℝ) (l : Fin k) (β : Bool)
    (r₀ : Rows (Fin k)) (a₀ : Fin k → ℝ) (j : Fin k) (u v r c : ℝ) :=
  W.V.move r (P (L p x l+u) 0) = P (L r₀ a₀ j+v) 0 ∧
    Ledger P p x z l β (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) c

def secure (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (s t : ℝ) (N : ℕ) (v : ℝ) :=
  room (x i) (N*|s|) v ∧ P (L p x i+v) 0 ∉ PathCost.faults W s t N

theorem secure.flip (h : secure W P p x i s t N v) : secure W P p x i (-s) (-t) N v := by
  simpa only [secure,PathCost.faults,abs_neg,neg_neg,union_comm] using h

theorem secure.echo (h : secure W P p x i s t N v) (Z : Floor W p x z d P)
    (hn : M₁ ≤ N) :
    v+M₁*s ∈ Ico 0 (x i) ∧ Echo W P p x i (M₁*s) (M₁*t) v := by
  have hv := Gust.step_mem h.1 hn
  have h₀ := Gust.step_mem h.1 (Nat.zero_le _)
  simp only [Nat.cast_zero,zero_mul,add_zero] at h₀
  refine ⟨hv,?_⟩
  have hf : P (L p x i+v) 0 ∉ failed W s t N := fun ha ↦ h.2 (Or.inl ha)
  unfold Echo
  rw [Ferry.moves hf hn]
  exact Z.along i _ _ _ h₀ hv ⟨le_rfl,Z.pos _⟩

end Weir
end Riding
end Defect
end PMix.Fixed
