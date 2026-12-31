module

public import PCoeff.WakeFork

/-! # Successive whole returns to the large column -/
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


theorem roll (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i))
    (hv : u + N * p.jump x i ∈ Ico 0 (x i)) (y : ℝ) :
    W.V.move (N * height p z i) (P (L p x i+u) y) =
      P (L p x i+(u + N * p.jump x i)) y := by
  induction N with
  | zero => simp only [Nat.cast_zero,zero_mul,add_zero,W.V.zero]
  | succ N ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hv
    have ha : u + N * p.jump x i ∈ Ico 0 (x i) := by
      rcases le_total 0 (p.jump x i) with h|h
      · exact ⟨add_nonneg hu.1 (mul_nonneg (by positivity) h),by linarith only [h,hv.2]⟩
      exact ⟨by linarith only [h,hv.1],lt_of_le_of_lt
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)) hu.2⟩
    rw [Nat.cast_succ,add_mul,one_mul,W.V.add,ih ha,Z.up,add_comm y,
      height_roof,Z.over i _ ha,add_mul,one_mul]
    apply congrArg (fun a ↦ P a y)
    change R p x i+(u+↑N*p.jump x i) = L p x i+(u+(↑N*p.jump x i+p.jump x i))
    unfold L R Rows.jump
    ring

end Wake
end Riding
end Defect
end PMix.Fixed
