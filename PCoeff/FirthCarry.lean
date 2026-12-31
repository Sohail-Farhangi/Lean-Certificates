module

public import PCoeff.FjordBound
public import PCoeff.EdgeShare

/-! # Transporting restricted widths from one row to the other -/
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


def Carried (p : Rows (Fin k)) (x : Fin k → ℝ) (G S : Set ℝ) :=
  ∀ i u, u ∈ Ico (0:ℝ) (x i) → (L p x i+u ∈ G ↔ R p x i+u ∈ S)

def sizes (p : Rows (Fin k)) (x : Fin k → ℝ) (G : Set ℝ) (i : Fin k) :=
  share G (piece p.top x i)

theorem Carried.part (h : Carried p x G S) (hu : u ≤ x i) :
    share G (Ico (L p x i) (L p x i+u)) = share S (Ico (R p x i) (R p x i+u)) := by
  have he : G ∩ Ico (L p x i) (L p x i+u) =
      (· + (R p x i-L p x i)) ⁻¹' (S ∩ Ico (R p x i) (R p x i+u)) := by
    ext a
    simp only [mem_inter_iff,mem_preimage,mem_Ico]
    have ha : (L p x i ≤ a ∧ a < L p x i+u) ↔
        (R p x i ≤ a+(R p x i-L p x i) ∧ a+(R p x i-L p x i) < R p x i+u) := by
      constructor <;> intro h' <;> constructor <;> linarith only [h'.1,h'.2]
    rw [← ha]
    apply and_congr_left
    intro h'
    have hh := h i (a-L p x i) ⟨sub_nonneg.mpr h'.1,by linarith only [hu,h'.2]⟩
    rwa [add_sub_cancel,show R p x i+(a-L p x i) = a+(R p x i-L p x i) by ring] at hh
  rw [share,he,measureReal_def,measure_preimage_add_right]
  rfl

theorem Carried.full (h : Carried p x G S) (i : Fin k) :
    sizes p x G i = share S (piece p.bottom x i) := h.part le_rfl

end Firth
end Riding
end Defect
end PMix.Fixed
