module

public import PCoeff.StraitBefore
public import PCoeff.StraitReturning

/-! # Linking a successful switch with its actual intervening count -/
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


namespace Strait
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


theorem Setting.switch
    (H₁ : Setting Z J r₀ a₀ l j β γ s N M₁)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hu : u ∈ clear W P p x l s t N) (hv : v ∈ clear W P r₀ a₀ j s t N)
    (hd : Cut p x l G S)
    (he : (p.iet x)^[n₀] (L p x l+u) = L r₀ a₀ j+v)
    (ha : ∀ m < n₀, (p.iet x)^[m] (L p x l+u) ∉ p.iet x ⁻¹' I) :
    ∃ r c₁ c₂, 1 ≤ c₁ ∧ 0 < c₂ ∧ Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) r c₁ c₂ ∧
      c₁ ≤ tally (p.iet x) I (strip p x l \ I) n₀ (L p x l+u) := by
  have ha' := Ferry.base Z (situated H₁.broad hu.1)
  have hb' := Ferry.base Z₁ (situated H₁.broad' hv.1)
  obtain ⟨o,b,ho,hl⟩ := Ferry.earlier Z H₁.walk H₁.widths H₁.avoid hb'
  obtain ⟨r,c,hr,hr',hc,hc'⟩ := count_before Z hd H₁.side (situated H₁.broad hu.1)
    (fun i _ hi ↦ (hi.equal ho Z).1.symm ▸ hl) he ha
  have hg : |p.jump x l| ≤ x l := by linarith only [H₁.pos,H₁.broad]
  have hg' : |r₀.jump a₀ j| ≤ a₀ j := by linarith only [H₁.pos',H₁.broad']
  obtain ⟨c₁,c₂,h₁,h₂,h⟩ := Ferry.link Z H₁.walk H₁.widths Z₁ H₁.avoid
    hg H₁.side hg' H₁.side' ha' hb' hr hr'
  have h₂' : 0 < c₂ := zero_lt_one.trans_le h₂
  have h₁' := H₁.returning Z₁ hu hv h h₂'
  rw [hc.unique Z H₁.independent h.2.1] at hc'
  refine ⟨r,c₁,c₂,?_,h₂',h,(le_add_of_nonneg_right (waiting_range ..).1).trans hc'⟩
  by_contra! h₀
  exact h₁'.ne' (Meter.whole (h.2.1.read Z ha' ho) h₁ h₀)

end Strait
end Riding
end Defect
end PMix.Fixed
