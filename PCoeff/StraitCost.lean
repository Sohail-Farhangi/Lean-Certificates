module

public import PCoeff.StraitSetting
public import PCoeff.StraitPair
public import PCoeff.FerrySign

/-! # The weighted comparison at clear endpoints -/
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


theorem Setting.cost
    (H₁ : Setting Z J r₀ a₀ l j β γ s N M₁)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hu : u ∈ clear W P p x l s t N) (hv : v ∈ clear W P r₀ a₀ j s t N)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) r c₁ c₂)
    (h₂ : 0 < c₂)
    (hd : Screen p x l I G S)
    (hA : |p.jump x l| ≤ 2*(share G (strip p x l)-flux I G))
    (hB : 8*share G (strip r₀ a₀ j) ≤ |r₀.jump a₀ j|) :
    N*|s| ≤ 10*((c₁+1)*flux I G) := by
  obtain ⟨U,hf⟩ := H₁.facing
  obtain ⟨w₁,ha,j₁,he⟩ := Chime.wrap H₁.pos (x l/4) (N*s) u
  obtain ⟨w₂,hb,j₂,he'⟩ := Chime.wrap H₁.pos' (a₀ j/4) (N*s) v
  have hc' := Ferry.project Z H₁.walk H₁.widths Z₁ H₁.avoid hf H₁.small H₁.broad H₁.broad'
    H₁.room H₁.room' hu.1 hv.1 hu.2 hv.2 hc le_rfl ha hb he he'
  have h := (Ferry.orthogonal H₁.walk Z.valid H₁.widths hf H₁.small).2
  have hg : |r₀.jump a₀ j| ≤ a₀ j := by linarith only [H₁.broad',H₁.pos']
  have hr := hc.2.2.positive Z₁ H₁.independent' hg H₁.side' hc.1 h₂
  have hr' := hc'.2.2.positive Z₁ H₁.independent' hg H₁.side' hc'.1 h₂
  have ht : |(N:ℝ)*s| = N*|s| := by rw [abs_mul,Nat.abs_cast]
  rw [← ht]
  exact pair hd Z H₁.walk H₁.widths Z₁ H₁.independent H₁.side H₁.avoid h H₁.broad'
    hA hB (H₁.long.trans_eq ht.symm) (H₁.long'.trans_eq ht.symm)
    hu.1 hv.1 ha hb he he' hr.le hr'.le hc hc'

end Strait
end Riding
end Defect
end PMix.Fixed
