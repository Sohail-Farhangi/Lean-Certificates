module

public import PCoeff.GlenThrough

/-! # Two fixed central offsets cover every last departure -/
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


namespace Glen
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}


theorem align (hg : 0 < |g|) (hb : 4*|g| ≤ b) :
    ∃ n : ℕ, ∀ a ∈ Ico 0 b, a+g ∉ Ico 0 b →
      a-n*g ∈ Ico (b/4) (b/4+|g|) ∨ a-((n:ℝ)+1)*g ∈ Ico (b/4) (b/4+|g|) := by
  rcases le_total 0 g with h|h
  · rw [abs_of_nonneg h] at hg hb ⊢
    let n := ⌊(b-g-b/4)/g⌋₊
    have hl : (n:ℝ)*g ≤ b-g-b/4 :=
      (le_div_iff₀ hg).mp (Nat.floor_le (div_nonneg (by linarith only [hb,hg]) h))
    have ht : b-g-b/4 < ((n:ℝ)+1)*g := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)
    refine ⟨n,fun a ha he ↦ ?_⟩
    have hz : b ≤ a+g := le_of_not_gt (fun hh ↦ he ⟨add_nonneg ha.1 h,hh⟩)
    by_cases hc : a-n*g < b/4+g
    · exact Or.inl ⟨by linarith only [hz,hl],hc⟩
    exact Or.inr ⟨by linarith only [hc],by linarith only [ht,ha.2]⟩
  rw [abs_of_nonpos h] at hg hb ⊢
  let n := ⌊(b/4)/ (-g)⌋₊
  have hl : (n:ℝ)* (-g) ≤ b/4 :=
    (le_div_iff₀ hg).mp (Nat.floor_le (div_nonneg (by linarith only [hb,hg]) hg.le))
  have ht : b/4 < ((n:ℝ)+1)* (-g) := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)
  refine ⟨n,fun a ha he ↦ ?_⟩
  have hz : a+g < 0 := lt_of_not_ge (fun hh ↦ he ⟨hh,by linarith only [h,ha.2]⟩)
  by_cases hc : b/4 ≤ a-n*g
  · exact Or.inl ⟨hc,by linarith only [hz,hl]⟩
  exact Or.inr ⟨by linarith only [ha.1,ht],by linarith only [hc]⟩

end Glen
end Riding
end Defect
end PMix.Fixed
