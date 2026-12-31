module

public import PCoeff.FirthIdentity

/-! # Sandwiching the strip between two displaced starts -/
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


theorem Cut.sandwich (h : Cut p x l G S)
    (hu : u ∈ lane p x l) (hd : |p.jump x l| ≤ δ) (ha : 0 ≤ u-δ) :
    |p.jump x l| - loss p x l G ≤
      lengthTo G (L p x l+(u+δ)) - lengthTo G (L p x l+(u-δ)) := by
  have h₀ : 0 ≤ δ := (abs_nonneg _).trans hd
  have hs : strip p x l ⊆ Ico (L p x l+(u-δ)) (L p x l+(u+δ)) := by
    intro m hm
    exact ⟨by linarith only [hu.2,hm.1,hd],by linarith only [hu.1,hm.2,hd]⟩
  rw [interval h.source (add_nonneg (show 0 ≤ L p x l from position_nonneg _ _ h.pos) ha)
    (show L p x l+(u-δ) ≤ L p x l+(u+δ) by linarith only [h₀]),add_sub_cancel_left,
    ← h.split_length,add_sub_cancel_right]
  exact measureReal_mono (inter_subset_inter (Subset.refl _) hs)
    (measure_ne_top_of_subset inter_subset_right (by simp))

theorem hidden (hG : MeasurableSet G) (hx : ∀ i, 0 < x i)
    (h : Disjoint G (piece p.top x i))
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x i)) :
    lengthTo G (L p x i+u) = lengthTo G (L p x i+v) := by
  have he (a) (ha : a ∈ Ico 0 (x i)) : lengthTo G (L p x i+a) = lengthTo G (L p x i) := by
    have h₀ : 0 ≤ L p x i := position_nonneg _ _ hx
    have hd : Disjoint G (Ico (L p x i) (L p x i+a)) :=
      h.mono_right (Ico_subset_Ico_right (add_le_add_right ha.2.le _))
    rw [interval hG h₀ (le_add_of_nonneg_right ha.1),share,Set.disjoint_iff_inter_eq_empty.mp hd,
      measureReal_empty,add_zero]
  exact (he u hu).trans (he v hv).symm

end Firth
end Riding
end Defect
end PMix.Fixed
