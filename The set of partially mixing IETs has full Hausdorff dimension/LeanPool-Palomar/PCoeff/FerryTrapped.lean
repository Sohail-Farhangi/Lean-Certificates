module

public import PCoeff.FerrySpread

/-! # A common pair of exceptional sets for every small displacement family -/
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
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}


def limited (A : Set ℝ) (n : ℕ) :=
  ¬ ∃ F : Fin (n+1) → ℝ, Function.Injective F ∧ ∀ i, F i ∈ A

theorem limited.of_cover {D : Finset ℝ} (hd : D.card ≤ N) (ha : G ⊆ D) : limited G N := by
  classical
  rintro ⟨F,hF,h⟩
  have hh : Finset.univ.image F ⊆ D := by
    intro x hx
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hx
    exact ha (h m)
  have he := (Finset.card_le_card hh).trans hd
  rw [Finset.card_image_of_injective _ hF,Finset.card_univ,Fintype.card_fin] at he
  exact (Nat.not_succ_le_self _) he

theorem trapped (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hf : facing p l U) (hg : |p.jump x l| < a₀ j)
    (hg₁ : 4*|p.jump x l| ≤ x l) (hg₂ : 4*|r₀.jump a₀ j| ≤ a₀ j)
    (hs₁ : 4*(N*|s|) ≤ x l) (hs₂ : 4*(N*|s|) ≤ a₀ j)
    (ha : u ∈ lane p x l) (hb : v ∈ lane r₀ a₀ j)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) r c₁ c₂)
    (hg₁' : 0 < |p.jump x l|) (hg₂' : 0 < |r₀.jump a₀ j|)
    (hfree : Bower.FreePair |p.jump x l| |r₀.jump a₀ j|)
    (hd : |p.jump x l| ≤ M₁*|s|) (hn : M₂*M₁ ≤ N)
    (hD : limited (disps W P p x z l β r₀ a₀ (undo J z) j γ c₁ c₂) M₂) (t : ℝ) :
    u ∈ Gust.lanes W P p x l s t (x l/4) N ∨
      v ∈ Gust.lanes W P r₀ a₀ j s t (a₀ j/4) N := by
  by_contra! h₀
  exact hD (spread Z h hw Z₁ hl hf hg hg₁ hg₂ hs₁ hs₂ ha hb h₀.1 h₀.2 hc
    hg₁' hg₂' hfree hd hn)

end Ferry
end Riding
end Defect
end PMix.Fixed
