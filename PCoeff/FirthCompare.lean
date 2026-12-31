module

public import PCoeff.FirthMeasured
public import PCoeff.FirthSandwich

/-! # A lower bound for the product of count and lost width -/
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


theorem compare
    (hd : Cut p x l G S) (Z : Floor W p x z d P)
    (h : Walk p J r₀) (hw : Widths J x a₀) (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hx : Independent x) (hf : Facing β (L p x l) (R p x l))
    (hG : Disjoint G (piece r₀.top a₀ j)) (hu : u ∈ lane p x l)
    (hg : |p.jump x l| ≤ δ)
    (ha : u-δ ∈ Ico 0 (x l)) (hb : v-δ ∈ Ico 0 (a₀ j))
    (ha' : u+δ ∈ Ico 0 (x l)) (hb' : v+δ ∈ Ico 0 (a₀ j))
    (hr : 0 ≤ r)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+(u-δ)) 0) (P (L r₀ a₀ j+(v-δ)) 0) r c₁ c₂)
    (hc' : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+(u+δ)) 0) (P (L r₀ a₀ j+(v+δ)) 0) r c₁ c₂) :
    |p.jump x l| ≤ (2*c₁+3)*loss p x l G := by
  obtain ⟨U,hU,hm⟩ := Firth.measured hd Z h hw Z₁ hx hf ha hb hr hc
  obtain ⟨V,hV,hn⟩ := Firth.measured hd Z h hw Z₁ hx hf ha' hb' hr hc'
  have he := identical hd.valid hx (U:=U) (V:=V) (by rw [hU,hV]; ring) (sizes p x G)
  rw [he,hidden hd.source Z₁.widths hG hb hb'] at hm
  rw [abs_le] at hm hn
  linarith only [hd.sandwich hu hg ha.1,hm.2,hn.1]

end Firth
end Riding
end Defect
end PMix.Fixed
