module

public import PCoeff.FirthCompare
public import PCoeff.FirthBoth

/-! # A small switch width forces many entries before any successful crossing -/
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

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}


theorem cost
    (hd : Cut p x l G S) (Z : Floor W p x z d P)
    (h : Walk p J r₀) (hw : Widths J x a₀) (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hx : Independent x) (hf : Facing β (L p x l) (R p x l))
    (hG : Disjoint G (piece r₀.top a₀ j)) (hl : l ∉ itinerary J j)
    (hg' : 4*|r₀.jump a₀ j| ≤ a₀ j)
    (hs₁ : 4*(N*|s|) ≤ x l) (hs₂ : 4*(N*|s|) ≤ a₀ j)
    (hu : u ∈ lane p x l) (hv : v ∈ lane r₀ a₀ j)
    (ha : u ∉ Gust.lanes W P p x l s t (x l/4) N)
    (hb : v ∉ Gust.lanes W P r₀ a₀ j s t (a₀ j/4) N)
    (hr : 0 ≤ r) (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) r c₁ c₂)
    (hg : |p.jump x l| ≤ N*|s|) :
    |p.jump x l| ≤ (2*c₁+3)*loss p x l G := by
  have h₀ (e) (he : e ∈ ({N*s,-(N*s)} : Set ℝ)) :
      u+e ∈ Ico 0 (x l) ∧ v+e ∈ Ico 0 (a₀ j) ∧
      Link W P p x z l β r₀ a₀ (undo J z) j γ
        (P (L p x l+(u+e)) 0) (P (L r₀ a₀ j+(v+e)) 0) r c₁ c₂ := by
    obtain ⟨_,rfl,hu',h₁⟩ := Firth.both Z hd.broad hs₁ hu ha e he
    obtain ⟨_,rfl,hv',h₂⟩ := Firth.both Z₁ hg' hs₂ hv hb e he
    exact ⟨hu',hv',Ferry.partner Z h hw Z₁ hl (situated hd.broad hu) (situated hg' hv)
      hu' hv' h₁ h₂ hc⟩
  have he : (N:ℝ)*|s| ∈ ({N*s,-(N*s)} : Set ℝ) ∧
      -((N:ℝ)*|s|) ∈ ({N*s,-(N*s)} : Set ℝ) := by
    rcases le_total 0 s with h'|h'
    · simp [abs_of_nonneg h']
    simp [abs_of_nonpos h',mul_neg]
  have h₁ := h₀ _ he.1
  have h₂ := h₀ _ he.2
  simp only [← sub_eq_add_neg] at h₂
  exact Firth.compare hd Z h hw Z₁ hx hf hG hu hg h₂.1 h₂.2.1 h₁.1 h₁.2.1 hr h₂.2.2 h₁.2.2

end Firth
end Riding
end Defect
end PMix.Fixed
