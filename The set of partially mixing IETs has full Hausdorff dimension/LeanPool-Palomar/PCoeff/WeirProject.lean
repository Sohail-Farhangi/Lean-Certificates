module

public import PCoeff.WeirBeam

/-! # Projection without a second ledger -/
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


theorem project (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hg : 4*|p.jump x l| ≤ x l) (hs : 4*(N*|s|) ≤ x l)
    (hu : u ∈ clear W P p x l s t N) (hv : secure W P r₀ a₀ j s t N v)
    (hc : BeamAt W P p x z l β r₀ a₀ j u v r c) (hn : M₁ ≤ N)
    (ha : a ∈ lane p x l) (he : a-u = M₁*s+j₁*p.jump x l) :
    BeamAt W P p x z l β r₀ a₀ j a (v+M₁*s) (-(j₁*height p z l)+r) c := by
  obtain ⟨hu',hu₀⟩ := Ferry.echoes Z hg hs hu.1 hu.2 hn
  obtain ⟨hv',hv₀⟩ := hv.echo Z₁ hn
  have hr := Chime.Run.roll (j₁:=j₁) Z hu' (situated hg ha) (by linarith only [he]) β
  have h₀ := hc.2.slide Z (Ferry.self (Ferry.base Z (situated hg hu.1)) (Ferry.base Z hu') l)
    (Ferry.back Z h hw (hv.1.mem (by positivity)) hv' ⟨le_rfl,Z₁.high _⟩ l)
  have h₁ : Ledger P p x z l β (P (L p x l+(u+M₁*s)) 0) (P (L p x l+a) 0) 0 :=
    ⟨l,l,_,_,Ferry.base Z hu',Ferry.base Z (situated hg ha),hr.2⟩
  refine ⟨?_,by simpa only [neg_zero,zero_add] using h₁.flip.join Z h₀⟩
  rw [← hr.1,← W.V.add,← add_assoc,add_neg_cancel,zero_add]
  unfold Echo at hu₀ hv₀
  rw [← hu₀,← hv₀,← W.V.add,add_comm,W.V.add,hc.1]

end Weir
end Riding
end Defect
end PMix.Fixed
