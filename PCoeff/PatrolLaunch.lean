module

public import PCoeff.PatrolShift
public import PCoeff.PatrolCentered
public import PCoeff.PatrolCarry

/-! # A clean positive-time link from the core to any sufficiently large set -/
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


namespace Patrol
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter


variable {D E F₁ : Set X}

theorem launch [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) (hd : 0 < d) (hc : Calibrated Z hm K) (hk : 0 < K)
    (hx : Independent x) (hf : Grid f) (hs : x ⬝ᵥ f = s) (hl : |s| ≤ x l)
    (hg : |p.jump x l| ≤ e) (hw : 8*e ≤ x l) (ht : 0 ≤ t)
    (hb : 2*K*error W s t ≤ x l*height p z l) (hL : 40*K ≤ t*|p.jump x l|)
    (hD : MeasurableSet D) (he : MeasurableSet E) (hF : MeasurableSet F₁)
    (hB : x l*height p z l*error W s t + 24*K*(2*μ.real E + μ.real F₁) <
      x l*height p z l*μ.real D) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ q ∈ core P p x z l e,
      q ∉ E ∧ W.V.move r q ∈ D ∧ W.V.move r q ∉ F₁ := by
  have hg' := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hL) ht
  obtain ⟨b,h₁,h₂⟩ := centered Z (hg'.trans_le hg) hg' hg hw
  have h := dense Z hd hc hk hx hf hs hl (by linarith only [hg,hg',hw]) ht hb hL
  exact h.shift (inside_meas Z hm measurableSet_Ico Subset.rfl) hD he hF hk.le
    (mul_nonneg (Z.widths _).le (Z.high _).le) h₁ h₂ hB

end Patrol
end Riding
end Defect
end PMix.Fixed
