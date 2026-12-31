module

public import PCoeff.FerryTurn
public import PCoeff.FerryCombine

/-! # Paired slides followed by independently chosen turns -/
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


theorem adjust (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hf : facing p l U) (hg : |p.jump x l| < a₀ j)
    (ha : u ∈ Ico 0 (x l)) (hb : v ∈ Ico 0 (a₀ j))
    (ha' : u+s ∈ Ico 0 (x l)) (hb' : v+s ∈ Ico 0 (a₀ j))
    (hu : Echo W P p x l s t u) (hv : Echo W P r₀ a₀ j s t v)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) r c₁ c₂)
    (ha₁ : w₁ ∈ Ico 0 (x l)) (hb₁ : w₂ ∈ Ico 0 (a₀ j))
    (he : w₁ = u+s+j₁*p.jump x l) (he' : w₂ = v+s+j₂*r₀.jump a₀ j) :
    Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+w₁) 0) (P (L r₀ a₀ j+w₂) 0)
      (-(j₁*height p z l)+r+j₂*height r₀ (undo J z) j) c₁ c₂ := by
  subst w₁ w₂
  have h₀ := partner Z h hw Z₁ hl ha hb ha' hb' hu hv hc
  obtain ⟨h₁,h₂⟩ := orthogonal h Z.valid hw hf hg
  have h₃ := depart Z h hw hl h₁ ha' ha₁ β γ
  have h₄ := arrive Z h hw Z₁ h₂ hb' hb₁ β γ
  simpa only [neg_zero,zero_add,add_zero] using (h₃.reverse.join Z Z₁ h₀).join Z Z₁ h₄

end Ferry
end Riding
end Defect
end PMix.Fixed
