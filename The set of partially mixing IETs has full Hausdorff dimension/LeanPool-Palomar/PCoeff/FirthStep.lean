module

public import PCoeff.FirthCut
public import PCoeff.FirthReserve

/-! # Stepwise payment from the entry count -/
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


theorem Cut.step (h : Cut p x l G S) (hI : volume I ≠ ∞)
    (hC : ∀ t ∉ I, t ∈ G ↔ t ∈ S)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (he : R p x i+u = L p x j+v) :
    |lengthTo G (L p x j+v)-lengthTo G (L p x i+u)-p.jump (sizes p x G) i| ≤
      (enter l i j+waiting p x l i u-waiting p x l j v)*volume.real (I \ G) := by
  have hb : L p x j+v ∈ Icc (0:ℝ) (∑ m, x m) := by
    have hh := piece_subset_base h.valid.1 (fun m ↦ (h.valid.2.2 m).1) h.pos j (cell_piece hv)
    exact ⟨hh.1,hh.2.le⟩
  have hf := h.move.shift h.valid h.pos h.source h.target (show u ∈ Icc 0 (x i) from ⟨hu.1,hu.2.le⟩)
  rw [he] at hf
  rw [sub_sub,← hf]
  have ha : 0 ≤ volume.real (I \ G) := measureReal_nonneg
  obtain ⟨ha',he'⟩ := reserve he l
  by_cases ht : L p x j+v ∈ strip p x l
  · obtain ⟨hj,hv'⟩ := (h.belongs hv).mp ht
    exact (discrepancy h.source h.target hI hC h.total hb).trans
      (le_mul_of_one_le_left ha (le_sub_iff_add_le.mpr (he' hj hv')))
  rw [outside h.source h.target h.equal h.total hb ht,sub_self,abs_zero]
  exact mul_nonneg (sub_nonneg.mpr ha') ha

end Firth
end Riding
end Defect
end PMix.Fixed
