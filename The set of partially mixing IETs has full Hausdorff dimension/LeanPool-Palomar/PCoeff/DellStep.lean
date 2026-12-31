module

public import PCoeff.DellSieve

/-! # One-step change of weighted length counted by the last coefficient -/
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


namespace Dell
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


theorem Sieve.step (h : Sieve p x l I G S) (hu : u ∈ Ico 0 (x i)) :
    |lengthTo G (R p x i+u)-lengthTo G (L p x i+u)-p.jump (sizes p x G) i| ≤
      (letter p i l)*flux I G := by
  have hb : R p x i+u ∈ Icc (0:ℝ) (∑ m, x m) := by
    have hh := piece_subset_base h.valid.2.1 (fun m ↦ (h.valid.2.2 m).2) h.pos i
      (show R p x i+u ∈ piece p.bottom x i from
        ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩)
    exact ⟨hh.1,hh.2.le⟩
  have hf := h.move.shift h.valid h.pos h.source h.target (show u ∈ Icc 0 (x i) from ⟨hu.1,hu.2.le⟩)
  have ht := h.move.total_eq h.valid h.pos h.source h.target
  rw [sub_sub,← hf,Dell.land h.valid h.pos h.last hu]
  by_cases hd : R p x i+u ∈ Dell.rim p x l
  · rw [indicator_of_mem hd,one_mul]
    exact discrepancy h.source h.target (measure_ne_top_of_subset h.sub measure_Ico_lt_top.ne)
      h.agree ht hb
  have ha : ∀ a ∉ Dell.rim p x l, a ∈ G ↔ a ∈ S :=
    fun _ ha ↦ h.agree _ (mt (fun h₀ ↦ h.sub h₀) ha)
  rw [Firth.outside h.source h.target ha ht hb hd,sub_self,abs_zero,indicator_of_notMem hd,zero_mul]

end Dell
end Riding
end Defect
end PMix.Fixed
