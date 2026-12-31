module

public import PCoeff.WeirSwitch

/-! # Integrating the first charges up to an arbitrary target -/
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


namespace Weir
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

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}

open Ria Fjord


def Core (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (s t : ℝ) (N : ℕ) (D : Set ℝ) (v : ℝ) :=
  secure W P p x l s t N v ∧ room (x l) (2*(N*|s|)) v ∧
    ∀ G, MeasurableSet G → Disjoint G D →
      2*|lengthTo G (L p x l+v+N*s)-lengthTo G (L p x l+v+-(N*s))| ≤ 3*(N*|s|)

def Target (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (s t : ℝ) (N : ℕ) (D : Set ℝ) :=
  ∀ a ∈ D, ∃ v, Core W P p x l s t N D v ∧ a = L p x l+v

theorem Setup.budget
    (H₁ : Setup Z J r₀ a₀ l j β s N M₁)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hI : MeasurableSet I) (hi : I = patch W P p x l s t N)
    (hd : Screen p x l I G S) (he : G = keep (p.iet x) (ret p x) I D)
    (hD : Target W P r₀ a₀ j s t N D)
    (h : ∀ u ∈ clear W P p x l s t N, ∀ v, Core W P r₀ a₀ j s t N D v →
      ∀ r c₁, 1 ≤ c₁ → BeamAt W P p x z l β r₀ a₀ j u v r c₁ → c ≤ c₁) :
    c * flux I G ≤ volume.real (strip p x l \ I) := by
  apply charge hd hI
  intro a ha
  rw [he,Firth.lost] at ha
  obtain ⟨ha,n,hn,h₀⟩ := ha
  obtain ⟨u,hu,rfl⟩ := Strait.offset (hi ▸ ha : a ∈ patch W P p x l s t N)
  obtain ⟨v,hv,hv'⟩ := hD _ hn
  obtain ⟨r,c₁,h₁,hc,hc'⟩ := H₁.switch Z₁ hl hu hv.1 hv.2.1 hd.cut hv' h₀
  exact ⟨n,(h _ hu _ hv _ _ h₁ hc).trans hc'⟩

end Weir
end Riding
end Defect
end PMix.Fixed
