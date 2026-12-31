module

public import PCoeff.PathTransport
public import PCoeff.WakeFit

/-! # Choosing a signed comparison for the direction opposite the column -/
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


namespace Windward
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


def Match (β : Bool) (N n : ℕ) (d g : ℝ) :=
  ∃ m : ℕ, ∃ s : ℝ, |s| = d ∧ Against β s ∧ m ≤ N ∧
    N*|m*s-(-(n:ℝ)*g)| < |g| ∧
    |g|+N*|m*s|+|-(n:ℝ)*g| ≤ need N*d

theorem select (hN : 0 < N) (hd : 0 < e) (hg : 0 < |p.jump x l|)
    (hl : |p.jump x l| ≤ N*e) (hf : Keel.Facing β (L p x l) (R p x l)) :
    ∃ n : ℕ, 0 < n ∧ |n*p.jump x l| ≤ (N+1)*e ∧ Match β N n e (p.jump x l) := by
  obtain ⟨m,n,hm,hn,h₁,h₂⟩ := approx_pos hN hd hg hl
  have h₃ : |(n:ℝ)*p.jump x l| ≤ (N+1)*e := by rwa [abs_mul,Nat.abs_cast]
  refine ⟨n,hn,h₃,m,Keel.sign β*e,?_,?_,hm,?_,?_⟩
  · cases β <;> simp [Keel.sign,abs_of_pos hd]
  · cases β <;> simp [Against,Keel.sign,hd.le]
  · unfold Keel.Facing L R at hf
    unfold Rows.jump at h₁ ⊢
    cases β
    · rw [abs_of_nonpos (sub_nonpos.mpr hf)] at h₁ ⊢
      rw [mul_neg,← neg_mul] at h₁
      simpa [Keel.sign] using h₁
    rw [abs_of_nonneg (sub_nonneg.mpr hf)] at h₁ ⊢
    rw [← abs_neg ((m:ℝ)*_ - _)]
    simpa [Keel.sign,sub_eq_add_neg,add_comm] using h₁
  have hi : |Keel.sign β*e| = e := by cases β <;> simp [Keel.sign,abs_of_pos hd]
  rw [abs_mul (m:ℝ),Nat.abs_cast,hi,neg_mul,abs_neg]
  unfold need
  linarith only [hl,h₃,hg,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ N by exact_mod_cast hm) hd.le)
    (Nat.cast_nonneg (α:=ℝ) N)]

end Windward
end Riding
end Defect
end PMix.Fixed
