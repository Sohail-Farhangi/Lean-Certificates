module

public import PCoeff.FogDetect

/-! # Linear readings in a suspension chart -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}


def omitFlag (A : List (Fin k)) (i : Fin k) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun m ↦ if m = i then 0 else readFlag A m

def gaugeRows (A B : List (Fin k)) (i j : Fin k) :
    (Fin k → ℝ) →ₗ[ℝ] ℝ × (Fin k → ℝ) × (Fin k → ℝ) :=
  (readFlag A i).prod ((omitFlag A i).prod (omitFlag B j))

theorem omit_at (A : List (Fin k)) (i m : Fin k) (z : Fin k → ℝ) :
    omitFlag A i z m = if m = i then 0 else position A z m := by
  by_cases hm : m = i <;> simp [omitFlag,hm,readFlag]

theorem gauge_inj (h : ∀ x, Only A B j x → x = 0) (i : Fin k) :
    Function.Injective (gaugeRows A B i j) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  apply h
  have h₁ : position A x i = 0 := congrArg Prod.fst hx
  have h₂ : omitFlag A i x = 0 := congrArg (fun z ↦ z.2.1) hx
  have h₃ : omitFlag B j x = 0 := congrArg (fun z ↦ z.2.2) hx
  constructor
  · intro m
    by_cases hm : m = i
    · rwa [hm]
    simpa [omit_at,hm] using congrFun h₂ m
  intro m hm
  simpa [omit_at,hm] using congrFun h₃ m

end Strand

end Hinge

end Prism
end PMix.Fixed
