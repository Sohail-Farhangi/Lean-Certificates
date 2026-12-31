module

public import PCoeff.StraitActual
public import PCoeff.FirthIdentity

/-! # Remaining fractions of the two strips -/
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


namespace Strait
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


theorem Screen.first_share (hd : Screen p x l I G S)
    (hI : 8*volume.real (strip p x l \ I) ≤ |p.jump x l|)
    (hF : flux I G ≤ volume.real (strip p x l \ I)) :
    |p.jump x l| ≤ 2*(share G (strip p x l)-flux I G) := by
  have hh : strip p x l \ G ⊆ (strip p x l \ I) ∪ (I \ G) := by
    intro a ha
    by_cases hi : a ∈ I
    · exact Or.inr ⟨hi,ha.2⟩
    exact Or.inl ⟨ha.1,hi⟩
  have h₁ : volume (strip p x l \ I) ≠ ∞ := measure_ne_top_of_subset sdiff_subset measure_Ico_lt_top.ne
  have h₂ : volume (I \ G) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hd.finite
  have h : loss p x l G ≤ volume.real (strip p x l \ I)+flux I G :=
    (measureReal_mono hh (measure_union_lt_top h₁.lt_top h₂.lt_top).ne).trans (measureReal_union_le ..)
  linarith only [hI,hF,h,hd.cut.split_length,abs_nonneg (p.jump x l)]

theorem other_share (hD : 8*volume.real (strip p x l \ D) ≤ |p.jump x l|)
    (hG : Disjoint G D) : 8*share G (strip p x l) ≤ |p.jump x l| := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ ?_) (by norm_num : (0:ℝ) ≤ 8)) hD
  · exact fun _ ha ↦ ⟨ha.2,disjoint_left.mp hG ha.1⟩
  exact measure_ne_top_of_subset sdiff_subset measure_Ico_lt_top.ne

end Strait
end Riding
end Defect
end PMix.Fixed
