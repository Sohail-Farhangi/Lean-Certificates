module

public import PCoeff.ChimeChange
public import PCoeff.ChimePeel

/-! # An exposed return forces a nearly integral displacement or a degenerate branch -/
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


namespace Chime
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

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


def Branch (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (a b r c : ℝ) :=
  a ∈ Icc (x i/8) (x i/2) ∧ a+b ∈ Icc (x i/8) (x i/2) ∧
  c ∈ Icc 0 |p.jump x i| ∧
  (∀ u ∈ Ico a (a+c), Echo W P p x i b r u) ∧
  (∀ u ∈ Ico (a+c) (a+|p.jump x i|), ¬ Echo W P p x i b r u)

theorem Branch.cost (h : Branch W P p x i a b r c)
    (Z : Floor W p x z d P) (hA : Calibrated Z hm K) (hK : 0 ≤ K)
    (hg : 8*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hd : 8*|s| ≤ x i) (he : e = s+j₁*p.jump x i) (he' : e ∈ Icc 0 |p.jump x i|)
    (t : ℝ) :
    x i*height p z i*Chime.margin c |p.jump x i| e ≤
      32*K*error W s t*|p.jump x i| := by
  obtain ⟨ha,hb,hc,h₁,h₂⟩ := h
  obtain ⟨F,h₃,h₄,h₅⟩ := peel a c |p.jump x i| e
  refine (mul_le_mul_of_nonneg_left h₃ (mul_nonneg (Z.widths i).le (Z.high i).le)).trans ?_
  exact Chime.change Z hA hK hg hg' hd he (by rw [abs_of_nonneg he'.1]; exact he'.2)
    ha hb (h₄.trans (Ico_subset_Ico_right (by linarith only [hc.2]))) t
    (fun u hu ↦ ⟨h₁ u (h₄ hu),h₂ _ (h₅ u hu)⟩)

end Chime
end Riding
end Defect
end PMix.Fixed
