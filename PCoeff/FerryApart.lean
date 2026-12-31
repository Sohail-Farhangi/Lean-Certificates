module

public import PCoeff.FerryProject
public import PCoeff.BowerFree

/-! # Incommensurability distinguishes the transverse displacements -/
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


namespace Ferry
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime


open Prism.Hinge.Strand.Gate.Bay

theorem apart (hf : Bower.FreePair |a| |b|) (ha : 0 < |a|) (hb : 0 < |b|)
    (he : (j₁:ℝ)*a = (j₂:ℝ)*b) : j₁ = 0 ∧ j₂ = 0 := by
  have h₀ := congrArg abs he
  have h (m : ℤ) : (m.natAbs:ℝ) = |(m:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  simp only [abs_mul,← h] at h₀
  by_cases hz : j₁ = 0
  · subst j₁
    simp only [Int.cast_zero,zero_mul] at he
    exact ⟨rfl,by exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right (abs_pos.mp hb)⟩
  have hz' : j₂ ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,zero_mul] at he
    exact (mul_ne_zero (by exact_mod_cast hz) (abs_pos.mp ha)) he
  exact (hf _ _ (Int.natAbs_pos.mpr hz) (Int.natAbs_pos.mpr hz') h₀).elim

end Ferry
end Riding
end Defect
end PMix.Fixed
