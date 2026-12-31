module

public import PCoeff.CapeWin

/-! # The flow error is subadditive for signed combinations -/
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


namespace Rill
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Prism.Shape Traverse.Region Return
variable {M₀ : List (Arrow (Fin k))} {J D n₁ : ℕ}

variable {v₁ v₂ : Fin k → ℝ} {m₀ : ℕ}


theorem minus (W : Axes μ) (a b s t : ℝ) :
    error W (a-s) (b-t) ≤ error W a b + error W s t := by
  simpa only [sub_sub_cancel] using short_difference W a b s (b-t)

theorem plus (W : Axes μ) (a b s t : ℝ) :
    error W (a+s) (b+t) ≤ error W a b + error W s t := by
  simpa only [symmetric,sub_neg_eq_add] using minus W a b (-s) (-t)

theorem copies (W : Axes μ) (a b : ℝ) (n : ℕ) :
    error W (n*a) (n*b) ≤ n*error W a b := by
  induction n with
  | zero =>
    have he : miss W 0 0 = ∅ := by ext; simp [miss,W.H.zero,W.V.zero]
    simp [error,he]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,add_mul,add_mul,one_mul,one_mul,one_mul]
    exact (plus W _ _ _ _).trans (add_le_add ih le_rfl)

end Rill
end Riding
end Defect
end PMix.Fixed
