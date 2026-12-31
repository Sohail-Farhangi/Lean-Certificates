module

public import PCoeff.ChimeAcross
public import PCoeff.MosaicSmall

/-! # One exterior label gives a return to the principal column -/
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


namespace Reed
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}

open Chime Mosaic
variable {m₂ m₃ : ℤ}


theorem zero (h : Rail p i) (x : Fin k → ℝ) : R p x i = 0 := h.start_eq x

theorem jump (h : Rail p i) (x : Fin k → ℝ) : p.jump x i = -L p x i := by
  simp [Rows.jump,h.start_eq,L]

theorem gap (h : Rail p i) (hx : ∀ i, 0 < x i) : |p.jump x i| = L p x i := by
  rw [jump h,abs_neg,abs_of_nonneg (position_nonneg _ _ hx)]

theorem facing (h : Rail p i) (hx : ∀ i, 0 < x i) :
    Keel.Facing false (L p x i) (R p x i) := by
  rw [zero h]
  exact position_nonneg _ _ hx

theorem back (Z : Floor W p x z d P) (h : Rail p i) (hg : |p.jump x i| ≤ x i)
    (hj : j ≠ i) (hv : v ∈ piece p.top x j) :
    v ∈ Ico 0 (x i) ∧ v + (p.jump x j + p.jump x i) ∈ Ico 0 (x i) := by
  rw [gap h Z.widths] at hg
  have hs : v - L p x j ∈ Ico 0 (x j) := by
    change L p x j ≤ v ∧ v < L p x j + x j at hv
    exact ⟨sub_nonneg.mpr hv.1,by linarith only [hv.2]⟩
  have hl : v < L p x i := hv.2.trans_le (h.small_end Z.widths hj)
  have hw : R p x j+(v-L p x j) ∈ piece p.bottom x j :=
    ⟨le_add_of_nonneg_right hs.1,add_lt_add_right hs.2 _⟩
  have h₁ : x i ≤ R p x j := h.bottom_le Z.widths hj
  have h₂ : R p x j+(v-L p x j) < L p x i+x i :=
    ((piece_subset_base Z.valid.2.1 (fun o ↦ (Z.valid.2.2 o).2) Z.widths j hw).2.trans_eq
      (h.last_eq x).symm)
  rw [jump h,show p.jump x j = R p x j-L p x j by rfl]
  exact ⟨⟨(position_nonneg _ _ Z.widths).trans hv.1,hl.trans_le hg⟩,
    by linarith only [hs.1,h₁,hg],by linarith only [h₂]⟩

end Reed
end Riding
end Defect
end PMix.Fixed
