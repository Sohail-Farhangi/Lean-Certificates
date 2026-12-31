module

public import PCoeff.ReedLift
public import PCoeff.ReedSplit

/-! # Solitary rows have no pair of exterior jumps one period apart -/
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


theorem apart (h : Rail p i) (hx : ∀ i, 0 < x i) (hi : Independent x)
    (hs : Solitary p) (hj : j ≠ i) (hl : l ≠ i)
    (he : p.jump x j + p.jump x i = p.jump x l) : j = l := by
  have hL : L p x l < L p x i :=
    (lt_add_of_pos_right _ (hx l)).trans_le (h.small_end hx hl)
  have hr : R p x l < R p x j := by
    rw [jump h,show p.jump x j = R p x j - L p x j by rfl,
      show p.jump x l = R p x l - L p x l by rfl] at he
    linarith only [he,hL,show 0 ≤ L p x j from position_nonneg _ _ hx]
  obtain ⟨q,B,hw,hn,hi',hj',hl'⟩ := Reed.split h hx hj hr
  apply hs _ ⟨_,hw⟩
  intro y
  have hu : q.jump y j = q.jump y l := by
    rw [Reed.shift h.ok hw hn hi',Reed.shift h.ok hw hn hi']
    simp only [hj',hl',ite_true,ite_false,add_zero]
    exact Reed.lift h.ok hi he _
  simpa only [height_jump,Pi.neg_apply,neg_inj] using hu

end Reed
end Riding
end Defect
end PMix.Fixed
