module

public import PCoeff.AltoScale
public import PCoeff.DefectExact
public import PCoeff.DefectDifference

/-! # Cost of a fixed repetition -/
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


namespace Alto
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}


open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}


theorem repeat_cost (W : Axes μ) (s t : ℝ) (N : ℕ) :
    error W (N*s) (N*t) ≤ N*error W s t := by
  induction N with
  | zero =>
    have he : miss W 0 0 = ∅ := by ext q; simp [miss,W.H.zero,W.V.zero]
    simp only [Nat.cast_zero,zero_mul,error,he,measureReal_empty,le_refl]
  | succ N ih =>
    have h := short_difference W (N*s) (N*t) (-s) (N*t+t)
    rw [sub_neg_eq_add,show (N:ℝ)*t-(N*t+t) = -t by ring,Defect.symmetric] at h
    rw [Nat.cast_succ,add_mul,add_mul _ 1,add_mul _ 1,one_mul,one_mul,one_mul]
    exact h.trans (add_le_add ih le_rfl)

end Alto
end Riding
end Defect
end PMix.Fixed
