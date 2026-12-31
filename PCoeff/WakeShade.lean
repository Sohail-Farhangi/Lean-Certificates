module

public import PCoeff.WakeColor

/-! # Transport of horizontal comparisons outside a finite exceptional set -/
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


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]


theorem commute (hc : q ∉ Beam.spoiled W s r N) (hn : M₁ ≤ N) :
    W.V.move r (W.H.move (M₁*s) q) = W.H.move (M₁*s) (W.V.move r q) := by
  induction M₁ with
  | zero => simp only [Nat.cast_zero,zero_mul,W.H.zero]
  | succ m ih =>
    have he : W.H.move (m*s) q ∉ clash W s r := fun hh ↦ hc
      (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr hn,hh⟩)
    rw [Nat.cast_succ,add_mul,one_mul,W.H.add,W.H.add,← ih (by omega)]
    exact not_not.mp he

theorem shade {δ : ℝ} (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i))
    (hc : P (L p x i+u) y ∉ Beam.lapse W δ r N) (hn : M₁ ≤ N)
    (hs : |s| = δ) (ha : v = u+M₁*s) :
    color W P p x i y r u = color W P p x i y r v := by
  have hp : P (L p x i+u) y ∉ Beam.spoiled W s r N := by
    subst δ
    rcases le_total 0 s with h|h
    · rw [abs_of_nonneg h] at hc
      exact fun he ↦ hc (.inl he)
    rw [abs_of_nonpos h] at hc
    unfold Beam.lapse at hc
    rw [neg_neg] at hc
    exact fun he ↦ hc (.inr he)
  rw [color_eq,ha,add_sub_cancel_left,← commute hp hn]
  rw [ha] at hv
  rw [height_roof] at hy
  rw [Z.along i _ _ _ hu hv hy]

end Wake
end Riding
end Defect
end PMix.Fixed
