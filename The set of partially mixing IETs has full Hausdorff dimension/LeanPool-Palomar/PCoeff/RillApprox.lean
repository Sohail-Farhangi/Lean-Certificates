module

public import PCoeff.RillBlend

/-! # A smaller displacement from two nonzero horizontal periods -/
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


theorem approximate (hN : 0 < N) (hd : 0 < |x ⬝ᵥ f|) (hg : 0 < |x ⬝ᵥ v₁|)
    (hl : |x ⬝ᵥ v₁| ≤ N*|x ⬝ᵥ f|) :
    ∃ (m n : ℕ) (v : Fin k → ℝ), 0 < m ∧ m ≤ N ∧ 0 < n ∧ Blend m n f v₁ v ∧
      N*|x ⬝ᵥ v| < |x ⬝ᵥ v₁| ∧ |n*(x ⬝ᵥ v₁)| ≤ (N+1)*|x ⬝ᵥ f| := by
  obtain ⟨m,n,s,hs,hm,hn,ha,hb⟩ := Wake.approx hN hd hg hl
  have hm' : 0 < m := by
    by_contra! hm'
    rw [show m = 0 by omega,Nat.cast_zero,zero_mul,zero_sub,abs_neg,abs_mul,Nat.abs_cast] at ha
    have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
    have h₂ : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ha.not_ge ((le_mul_of_one_le_left hg.le h₂).trans
      (le_mul_of_one_le_left (by positivity) h₁))
  rcases abs_eq_abs.mp hs with h|h
  · refine ⟨m,n,(m:ℝ) • f - (n:ℝ) • v₁,hm',hm,hn,.inr rfl,?_,hb⟩
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,← h]
    exact ha
  refine ⟨m,n,(m:ℝ) • f + (n:ℝ) • v₁,hm',hm,hn,.inl rfl,?_,hb⟩
  rw [h,show (m:ℝ)*(-(x ⬝ᵥ f))-n*(x ⬝ᵥ v₁) =
    -(m*(x ⬝ᵥ f)+n*(x ⬝ᵥ v₁)) by ring,abs_neg] at ha
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact ha

end Rill
end Riding
end Defect
end PMix.Fixed
