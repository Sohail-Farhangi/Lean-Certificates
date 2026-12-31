module

public import PCoeff.WeirBudget
public import PCoeff.WeirCost

/-! # A broad secure target cannot be reached -/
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



theorem Setup.closed
    (H₁ : Setup Z J r₀ a₀ l j β s N M₁)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hI : MeasurableSet I) (hi : I = patch W P p x l s t N)
    (hd : Screen p x l I G S) (he : G = keep (p.iet x) (ret p x) I D)
    (h₀ : 64*volume.real (strip p x l \ I) ≤ |p.jump x l|)
    (hD : Target W P r₀ a₀ j s t N D)
    (hu : u ∈ clear W P p x l s t N) (hv : Core W P r₀ a₀ j s t N D v)
    (he' : (p.iet x)^[n₀] (L p x l+u) = L r₀ a₀ j+v) : False := by
  have hG : Disjoint G D := by rw [he]; exact keep_miss
  obtain ⟨r,c,h₁,hc,_⟩ := H₁.switch Z₁ hl hu hv.1 hv.2.1 hd.cut he' (I:=∅) (by simp)
  have hf : flux I G ≤ volume.real (strip p x l \ I) := by
    simpa only [one_mul] using H₁.budget (c:=1) Z₁ hl hI hi hd he hD
      (fun _ _ _ _ _ _ h _ ↦ h)
  have hA := Weir.first_share hd h₀ hf
  have hpos : 0 < flux I G := by
    by_contra! hn
    have he' := le_antisymm hn (flux_nn _ _)
    have h := H₁.cost Z₁ hu hv.1 hc h₁ hd hA (hv.2.2 G hd.cut.source hG)
    rw [he',mul_zero,mul_zero] at h
    linarith only [H₁.pos,H₁.long,h]
  have hh := H₁.budget (c:=|p.jump x l| / flux I G) Z₁ hl hI hi hd he hD (by
    intro u hu v hv r c₁ hh h
    apply (div_le_iff₀ hpos).mpr
    have hb := H₁.cost Z₁ hu hv.1 h hh hd hA (hv.2.2 G hd.cut.source hG)
    rw [add_mul,one_mul] at hb
    linarith only [hb,H₁.long,h₀,hf,H₁.pos])
  rw [div_mul_cancel₀ _ hpos.ne'] at hh
  linarith only [hh,h₀,H₁.pos]

end Weir
end Riding
end Defect
end PMix.Fixed
