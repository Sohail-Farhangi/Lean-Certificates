module

public import PCoeff.AxisDual

/-! # Both halves of a branch midpoint lie inside the base -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}


theorem hub_inside (hp : p.Valid) (hx : ∀ i, 0 < x i) (hl : L = ∑ i, x i) (i : Fin k) :
    hub p x i ∈ Ioo 0 L := by
  have h := piece_subset_base hp.1 (fun o ↦ (hp.2.2 o).1) hx i
  have h₀ := h (show position p.top x i ∈ piece p.top x i from
    ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩)
  have h₁ := h (show hub p x i ∈ piece p.top x i by
    constructor <;> unfold hub <;> linarith [hx i])
  exact ⟨by unfold hub; linarith only [h₀.1,hx i],by rw [hl]; exact h₁.2⟩

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
