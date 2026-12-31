module

public import PCoeff.FerryMarginal
public import PCoeff.FirthObstruction
public import PCoeff.FerryBudget

/-! # Charging short runs at the reciprocal switch frequency -/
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


namespace Firth
open Ferry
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

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {C₀ : Set Ω} {ξ η : Ω → ℝ}


theorem bound (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hg₁ : 4*|p.jump x l| ≤ x l) (hg₂ : 4*|r₀.jump a₀ j| ≤ a₀ j)
    (hs₁ : 4*(N*|s|) ≤ x l) (hs₂ : 4*(N*|s|) ≤ a₀ j)
    (hg₁' : 0 < |p.jump x l|) (hg₂' : 0 < |r₀.jump a₀ j|)
    (hd : |p.jump x l| ≤ N*|s|) (hx : Independent x) (hf : Facing β (L p x l) (R p x l))
    (hA : Calibrated Z hm K) (hB : Calibrated Z₁ hm K) (hK : 0 ≤ K)
    (he : error W s t ≤ e)
    (hC : ν C₀ ≠ ∞) (h₁ : marginal ν C₀ ξ a₁) (h₂ : marginal ν C₀ η a₂)
    (h₁' : 0 ≤ a₁) (h₂' : 0 ≤ a₂)
    (hF : ∀ m ∈ C₀, ξ m ∈ lane p x l ∧ η m ∈ lane r₀ a₀ j ∧
      ∃ c₁ c₂ r, Link W P p x z l β r₀ a₀ (undo J z) j γ
        (P (L p x l+ξ m) 0) (P (L r₀ a₀ j+η m) 0) r c₁ c₂ ∧
        0 ≤ r ∧ (2*c₁+3)*volume.real (switches p x l (piece r₀.top a₀ j)) < |p.jump x l|) :
    ν.real C₀ ≤ a₁ * price K N e (p.jump x l) (x l*height p z l) +
      a₂ * price K N e (r₀.jump a₀ j) (a₀ j*height r₀ (undo J z) j) := by
  have ha := Ferry.bill Z hA hK hg₁ hg₁' hs₁ he
  have hb := Ferry.bill Z₁ hB hK hg₂ hg₂' hs₂ he
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ha h₁')
      (mul_le_mul_of_nonneg_left hb h₂'))
  refine marginals hC h₁ h₂ (Gust.measurable_lanes hm ..) (Gust.measurable_lanes hm ..)
    (finite_lanes W P _ _ _ s t _ N) (finite_lanes W P _ _ _ s t _ N) ?_
  intro m hm'
  obtain ⟨hu,hv,c₁,c₂,r,hc,hr,hc₁⟩ := hF m hm'
  by_contra! h₀
  exact hc₁.not_ge (Firth.obstruction hg₁ Z h hw Z₁ hx hf hl hg₂ hs₁ hs₂ hu hv
    h₀.1 h₀.2 hr hc hd)

end Firth
end Riding
end Defect
end PMix.Fixed
