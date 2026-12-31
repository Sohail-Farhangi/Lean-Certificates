module

public import PCoeff.FjordDifferent
public import PCoeff.FjordSeparation

/-! # A linear displacement bound independent of the second count -/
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


namespace Fjord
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
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}


def possible (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (l : Fin k) (β : Bool) (r₀ : Rows (Fin k)) (a₀ z₀ : Fin k → ℝ) (j : Fin k)
    (γ : Bool) (c₁ c₂ d u : ℝ) :=
  u ∈ lane p x l ∧ ∃ a ∈ lane r₀ a₀ j, a-u = d ∧ ∃ r, Link W P p x z l β r₀ a₀ z₀ j γ
    (P (L p x l+u) 0) (P (L r₀ a₀ j+a) 0) r c₁ c₂

theorem limit
    (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hg : 4*|p.jump x l| ≤ x l) (hg' : 4*|r₀.jump a₀ j| ≤ a₀ j)
    (hx : Independent x) (hy : Independent a₀)
    (hf : Facing β (L p x l) (R p x l)) (hf' : Facing γ (L r₀ a₀ j) (R r₀ a₀ j))
    (h₁ : c₁ ≤ N) (h₂ : 0 < c₂) :
    limited (disps W P p x z l β r₀ a₀ (undo J z) j γ c₁ c₂) (k*(N+2)+2) := by
  have hh : Fintype.card (Option (Fin k × Fin (N+2)))+1 = k*(N+2)+2 := by
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rw [← hh]
  refine separation (fun i : Option (Fin k × Fin (N+2)) ↦
    From W P p x z l β (tag P p x r₀ a₀ j i) (fee c₁ i))
    (fun _ _ _ hu hv ↦ hu.unique Z hx hg hf hv)
    (possible W P p x z l β r₀ a₀ (undo J z) j γ c₁ c₂)
    (fun _ hd ↦ hd) ?_
  intro d₁ d₂ u v hu hv he huv
  obtain ⟨hu,a,ha,rfl,r,hc⟩ := hu
  obtain ⟨hv,b,hb,rfl,t,hc'⟩ := hv
  exact different Z h hw Z₁ hl hg hg' hx hy hf hf' h₁ h₂ hu hv huv ha hc hb hc' he

end Fjord
end Riding
end Defect
end PMix.Fixed
