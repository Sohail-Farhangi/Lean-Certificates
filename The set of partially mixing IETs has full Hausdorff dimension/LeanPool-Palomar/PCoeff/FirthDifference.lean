module

public import PCoeff.FirthPosition

/-! # A defect confined to an interval controls all partial lengths -/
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


theorem increase (hI : volume I ≠ ∞) (hc : ∀ t ∉ I, t ∈ G ↔ t ∈ S) (u v : ℝ) :
    share S (Ico u v) ≤ share G (Ico u v) + volume.real (I \ G) := by
  have hs : S ∩ Ico u v ⊆ G ∩ Ico u v ∪ (I \ G) := by
    rintro t ⟨ht,h⟩
    by_cases h' : t ∈ G
    · exact .inl ⟨h',h⟩
    exact .inr ⟨Classical.byContradiction fun h₀ ↦ h' ((hc t h₀).mpr ht),h'⟩
  have h₁ : volume (G ∩ Ico u v) ≠ ∞ := measure_ne_top_of_subset inter_subset_right (by simp)
  have h₂ : volume (I \ G) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hI
  exact (measureReal_mono hs (measure_union_lt_top h₁.lt_top h₂.lt_top).ne).trans
    (measureReal_union_le ..)

theorem discrepancy (hG : MeasurableSet G) (hS : MeasurableSet S)
    (hI : volume I ≠ ∞) (hc : ∀ t ∉ I, t ∈ G ↔ t ∈ S)
    (he : lengthTo G M = lengthTo S M) (ht : t ∈ Icc 0 M) :
    |lengthTo G t - lengthTo S t| ≤ volume.real (I \ G) := by
  rw [interval hG ht.1 ht.2,interval hS ht.1 ht.2] at he
  rw [abs_le]
  have h₀ : lengthTo S t ≤ lengthTo G t + volume.real (I \ G) := increase hI hc _ _
  constructor
  · linarith only [h₀]
  linarith only [he,increase hI hc t M]

theorem outside (hG : MeasurableSet G) (hS : MeasurableSet S)
    (hc : ∀ t ∉ Ico a b, t ∈ G ↔ t ∈ S)
    (he : lengthTo G M = lengthTo S M) (ht : t ∈ Icc 0 M)
    (hn : t ∉ Ico a b) : lengthTo G t = lengthTo S t := by
  rcases lt_or_ge t a with hl|hl
  · have hh : G ∩ Ico 0 t = S ∩ Ico 0 t := by
      ext x
      exact and_congr_left fun hx ↦ hc x (fun h ↦ (hx.2.trans hl).not_ge h.1)
    rw [lengthTo,lengthTo,share,share,hh]
  have hb : b ≤ t := le_of_not_gt fun h ↦ hn ⟨hl,h⟩
  have hh : G ∩ Ico t M = S ∩ Ico t M := by
    ext x
    exact and_congr_left fun hx ↦ hc x (fun h ↦ h.2.not_ge (hb.trans hx.1))
  have h : share G (Ico t M) = share S (Ico t M) := by rw [share,share,hh]
  rw [interval hG ht.1 ht.2,interval hS ht.1 ht.2,h] at he
  exact add_right_cancel he

end Firth
end Riding
end Defect
end PMix.Fixed
