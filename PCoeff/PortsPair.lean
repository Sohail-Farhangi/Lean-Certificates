module

public import PCoeff.PortsFocus
public import PCoeff.PortsWidths

/-! # Excluding a second large top overlap -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}

variable (T : Deal p x z i B C ε)

include T

theorem Deal.excess (hf : Solitary p) (hj : j ≠ i)
    (hjl : L p x j < L p x l) (hli : L p x l < L p x i) :
    alpha p x i j * (L p z i - L p z l) ≤ ε := by
  by_cases hx : ε < alpha p x i j * L p z i
  · have h := after_rank T.last.valid T.pos hjl hli
    have hne : l ≠ j := by rintro rfl;exact (lt_irrefl _ hjl)
    have hl : high p z i j C ≤ L p z l :=
      high_le (T.room.1 l) fun _ hm ↦ (Cord.top_bounds hf T.last (T.focus hf hj hx) hm).2 l h hne
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) measureReal_nonneg).trans ?_
    exact (le_add_of_nonneg_left (burden_pos T.room x i j)).trans (T.up j)

  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (T.room.1 l))
    (show 0 ≤ alpha p x i j from measureReal_nonneg)) (le_of_not_gt hx)

theorem Deal.pair (hf : Solitary p) (hj : j ≠ i) (hl : l ≠ i)
    (hjl : L p x j < L p x l) (ha : a ≤ alpha p x i j) (hb : a ≤ x l)
    (h₀ : 0 ≤ a) :
    a * L p z i ≤ 2 * ε := by
  have hli : L p x l < L p x i := (lt_add_of_pos_right _ (T.pos l)).trans_le (T.last.top_tip T.pos hl)
  have h₁ : L p z l * a ≤ ε := (mul_le_mul_of_nonneg_left hb (T.room.1 l)).trans (T.top hl)
  rcases le_total (L p z i) (L p z l) with h|h
  · nlinarith only [h₁,mul_le_mul_of_nonneg_left h h₀,T.positive]
  have h₂ := (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)).trans (T.excess hf hj hjl hli)
  linarith only [h₁,h₂]

end Ports

end Riding

end Defect

end PMix.Fixed
