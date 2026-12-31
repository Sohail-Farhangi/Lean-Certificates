module

public import PCoeff.GlenAccess

/-! # A last-departure witness survives an arbitrary run of turns -/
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


theorem Access.roll (ha : Access p x l G (L r₀ a₀ i+u))
    (hp : p.Valid) (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀) (hx : ∀ i, 0 < a₀ i)
    (hi : l ∉ itinerary M₀ i) (hu : u ∈ Ico 0 (a₀ i))
    (hv : u + N * r₀.jump a₀ i ∈ Ico 0 (a₀ i)) :
    Access p x l G (L r₀ a₀ i+(u + N * r₀.jump a₀ i)) := by
  induction N with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero]
  | succ N ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc u] at hv ⊢
    have h₁ : u + N * r₀.jump a₀ i ∈ Ico 0 (a₀ i) := by
      rcases le_total 0 (r₀.jump a₀ i) with h'|h'
      · exact ⟨add_nonneg hu.1 (mul_nonneg (by positivity) h'),by linarith only [h',hv.2]⟩
      exact ⟨by linarith only [h',hv.1],lt_of_le_of_lt
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) h')) hu.2⟩
    have h₂ := (ih h₁).step hp h hw hi (cell_piece h₁)
    rw [(h.valid hp).iet_apply hx (cell_piece h₁),add_assoc] at h₂
    exact h₂

end Glen
end Riding
end Defect
end PMix.Fixed
