module

public import PCoeff.WeirGap
public import PCoeff.WeirPrice
public import PCoeff.WeirReturning

/-! # The switch cost from the two opposing projections -/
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


theorem Setup.cost
    (H₁ : Setup Z J r₀ a₀ l j β s N M₁)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hu : u ∈ clear W P p x l s t N) (hv : secure W P r₀ a₀ j s t N v)
    (hc : BeamAt W P p x z l β r₀ a₀ j u v r c) (h₁ : 1 ≤ c)
    (hd : Screen p x l I G S)
    (hA : 15*|p.jump x l| ≤ 16*(share G (strip p x l)-flux I G))
    (hB : 2*|lengthTo G (L r₀ a₀ j+v+N*s)-lengthTo G (L r₀ a₀ j+v+-(N*s))| ≤ 3*(N*|s|)) :
    N*|s| ≤ 10*((c+1)*flux I G) := by
  obtain ⟨w₁,ha,j₁,he⟩ := Chime.wrap H₁.pos (x l/4) (N*s) u
  obtain ⟨w₂,hb,j₂,he'⟩ := Chime.wrap H₁.pos (x l/4) (N*(-s)) u
  have hp := project Z H₁.walk H₁.widths Z₁ H₁.broad H₁.room hu hv hc le_rfl ha he
  have hm := project Z H₁.walk H₁.widths Z₁ H₁.broad (by simpa only [abs_neg] using H₁.room)
    (reflect hu) hv.flip hc le_rfl hb he'
  have hg : |p.jump x l| ≤ x l := by linarith only [H₁.pos,H₁.broad]
  have hpos := zero_lt_one.trans_le h₁
  have hr := hp.2.positive Z H₁.independent hg H₁.side hp.1 hpos
  have hr' := hm.2.positive Z H₁.independent hg H₁.side hm.1 hpos
  obtain ⟨a,h₂,ha'⟩ := hd.first Z H₁.independent H₁.side
  obtain ⟨b₁,h₃,hb₁⟩ := Weir.edge hd Z H₁.walk H₁.widths Z₁ H₁.independent H₁.side
    (situated H₁.broad ha) (Gust.step_mem hv.1 le_rfl) hr.le hp
  obtain ⟨b₂,h₄,hb₂⟩ := Weir.edge hd Z H₁.walk H₁.widths Z₁ H₁.independent H₁.side
    (situated H₁.broad hb) (Gust.step_mem hv.flip.1 le_rfl) hr'.le hm
  have ht : |(N:ℝ)*s| = N*|s| := by rw [abs_mul,Nat.abs_cast]
  rw [← ht] at hB ⊢
  have h₅ : L p x l+w₁-(L p x l+u) = N*s+j₁*p.jump x l := by linarith only [he]
  rw [mul_neg] at he'
  have h₆ : L p x l+w₂-(L p x l+u) = -(N*s)+j₂*p.jump x l := by linarith only [he']
  rw [← add_assoc] at h₃ hb₁
  rw [mul_neg,← add_assoc] at h₄ hb₂
  have h₇ := Strait.close (p:=p) (x:=x) (l:=l) hb ha
  have h₈ := Weir.gap H₁.independent h₂ h₃ h₄ h₅ h₆ h₇ (H₁.long.trans_eq ht.symm)
    (by linarith only [hA,ha'])
  have hl : 0 ≤ L p x l := position_nonneg _ _ Z.widths
  exact Weir.price hd.cut.source (add_nonneg hl (situated H₁.broad ha).1)
    (add_nonneg hl (situated H₁.broad hb).1) (by linarith only [h₇,H₁.long,ht]) hB hb₁ hb₂ h₈

end Weir
end Riding
end Defect
end PMix.Fixed
