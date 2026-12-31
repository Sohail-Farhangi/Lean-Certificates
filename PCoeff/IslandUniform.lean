module

public import PCoeff.IslandMerge

/-! # The uniform interior condition on a two-sided matrix sequence -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

open PMix.Tree PMix.Window.Mixed PMix.Wedge PMix.Lineage Matrix Real
open scoped Matrix
variable {k : ℕ} {A : β → Square k} {h : Row k} {δ a η t : ℝ}
    {ω : ℕ → β} {D : Settings A} {H : ℕ → Row k}


def Uniform (M : ℤ → Square k) :=
  ∀ B ζ : ℝ, 2 ≤ B → 0 < ζ → ∃ a η : ℝ, 0 < a ∧ 0 < η ∧
    ∀ᶠ m : ℕ in atTop, ∀ (j : ℕ) (s : ℤ) (H : ℕ → Row k) (b : ℕ), ζ*m < (j:ℝ) →
      (∀ i, 0 ≤ H b i) → 0 < total (H b) →
      (∀ r : ℕ, r < j + m → H (b+r+1) = H (b+r) ᵥ* M (s+r)) →
      ∀ t ∈ band B (H (b+j)), a*m < ((hits H η t (b+j) m).card:ℝ)

theorem height_next (A : β → Square k) (h : Row k) (ω : ℕ → β) (j) :
    height A h ω (j+1) = height A h ω j ᵥ* A (ω j) := by
  simp [height,word,multiply,Matrix.vecMul_vecMul]

end Islands

end PMix.Fixed
