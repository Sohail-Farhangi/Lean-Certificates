module

public import PCoeff.FjordMark

/-! # The first differing floor supplies a mark at cost one -/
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


namespace Fjord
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


theorem forked (Z : Floor W p x z d P) (hg : |p.jump x l| ≤ x l)
    (hf : Facing β (L p x l) (R p x l)) (hu : u ∈ Ico 0 (x i))
    (hv : v ∈ Ico 0 (x i)) (huv : u ≤ v) (hc : 0 ≤ c) (y : ℝ) :
    (∃ j a b, a ∈ Ico 0 (x j) ∧ b ∈ Ico 0 (x j) ∧
      R p x i+u = L p x j+a ∧ R p x i+v = L p x j+b) ∨
    Mark W P p x l β i y u v c := by
  obtain ⟨j,b,hb,he,_⟩ := Keel.step Z hv y
  rcases le_or_gt (L p x j) (R p x i+u) with ha|ha
  · exact .inl ⟨j,R p x i+u-L p x j,b,
      ⟨sub_nonneg.mpr ha,by linarith only [hb.2,he,huv]⟩,hb,by rw [add_sub_cancel],he⟩
  exact .inr (Fjord.first Z hg hf hu hv (a:=L p x j-R p x i)
    ⟨by linarith only [ha],by linarith only [he,hb.1]⟩ (add_sub_cancel ..) hc y)

end Fjord
end Riding
end Defect
end PMix.Fixed
