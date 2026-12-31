module

public import PCoeff.FennelLoss
public import PCoeff.FennelDiameter

/-! # A switch forces at least one sixteenth of the shift in flux -/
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


namespace Fennel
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

open Weir
variable {ε : ℝ}

open Dell Dune


def bad (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (s t : ℝ) :=
  (openBases W P s t 1)ᶜ ∩ Dune.middle (L p x l) (x l) |s|

def selected (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (s t : ℝ) :=
  Dell.rim p x l \ (bad W P p x l s t ∪ ((· + -|p.jump x l|) ⁻¹' bad W P p x l s t))

theorem prepared (Z : Floor W p x z d P) (h : ready p x l |s| a)
    (ha : a ∉ bad W P p x l s t) (hG : MeasurableSet G)
    (he : 4*volume.real (band p x l |s| \ G) ≤ |s|) :
    PreparedAt W P x s t G a := by
  have hr : room (x l) (2*|s|) (a-L p x l) := Dune.room_of_mem h.1
  have hm : L p x l + (a-L p x l) = a := add_sub_cancel ..
  have hw : secure W P p x l s t 1 (a-L p x l) := by
    refine ⟨?_,?_⟩
    · rw [Nat.cast_one,one_mul]
      constructor <;> linarith only [hr.1,hr.2,abs_nonneg s]
    rw [hm]
    exact fun hh ↦ ha ⟨fun hg ↦ hg hh,h.1⟩
  have hh := Dell.respond Z hw
  rw [hm] at hh
  exact ⟨hh,diameter_le hG (by
    have h₀ : 0 ≤ L p x l := position_nonneg _ _ Z.widths
    linarith only [h₀,hr.1,abs_nonneg s]) h.2 he measure_Ico_lt_top.ne⟩

end Fennel
end Riding
end Defect
end PMix.Fixed
