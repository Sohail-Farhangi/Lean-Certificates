module

public import PCoeff.ReedApart
public import PCoeff.ReedExposes

/-! # All exterior labels yield return branches in a solitary row -/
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


theorem bounds (h : Rail p i) (hx : ∀ i, 0 < x i) (hj : j ≠ i) :
    x i - L p x i < p.jump x j ∧ p.jump x j < x i + L p x i := by
  have hL : L p x j < L p x i :=
    (lt_add_of_pos_right _ (hx j)).trans_le (h.small_end hx hj)
  have hR : R p x j < L p x i + x i := (right_bound h.ok hx j).trans_eq (h.last_eq x).symm
  rw [show p.jump x j = R p x j-L p x j by rfl]
  constructor <;> linarith only [hL,hR,show 0 ≤ L p x j from position_nonneg _ _ hx,
    show x i ≤ R p x j from h.bottom_le hx hj]

theorem distinct (h : Rail p i) (hx : ∀ i, 0 < x i) (hi : Independent x)
    (hs : Solitary p) (hj : j ≠ i) : Distinct p x i j := by
  intro l hl m he
  have hj' := Reed.bounds h hx hj
  have hl' := Reed.bounds h hx hl
  have hn : -2 < m ∧ m < 2 := by
    have hp : 0 ≤ L p x i := position_nonneg _ _ hx
    rw [jump h,mul_neg] at he
    constructor
    · by_contra! hm
      have h' := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ -2 by exact_mod_cast hm) hp
      linarith only [he,hj'.2,hl'.1,h']
    by_contra! hm
    have h' := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ m by exact_mod_cast hm) hp
    linarith only [he,hj'.1,hl'.2,h']
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl|rfl|rfl
  · rw [Int.cast_neg,Int.cast_one,neg_one_mul] at he
    exact (Reed.apart h hx hi hs hj hl (by linarith only [he])).symm
  · rw [Int.cast_zero,zero_mul,add_zero] at he
    exact RankBand.Harbor.inject h.ok (hs p (reach_self p)) hi he.symm
  rw [Int.cast_one,one_mul] at he
  exact Reed.apart h hx hi hs hl hj he.symm

end Reed
end Riding
end Defect
end PMix.Fixed
