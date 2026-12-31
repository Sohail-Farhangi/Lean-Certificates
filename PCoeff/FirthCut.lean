module

public import PCoeff.FirthTotal
public import PCoeff.FirthShift
public import PCoeff.FirthDifference

/-! # A cut at a strip of exactly one jump width -/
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


def strip (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) :=
  Ico (L p x l+x l/4) (L p x l+x l/4+|p.jump x l|)

def loss (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (G : Set ℝ) :=
  volume.real (strip p x l \ G)

structure Cut (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (G S : Set ℝ) : Prop where
  valid : p.Valid
  pos : ∀ i, 0 < x i
  broad : 4*|p.jump x l| ≤ x l
  source : MeasurableSet G
  target : MeasurableSet S
  move : Carried p x G S
  equal : ∀ t ∉ strip p x l, t ∈ G ↔ t ∈ S

theorem Cut.total (h : Cut p x l G S) : lengthTo G (∑ i, x i) = lengthTo S (∑ i, x i) :=
  h.move.total_eq h.valid h.pos h.source h.target

theorem Cut.belongs (h : Cut p x l G S) (hu : u ∈ Ico 0 (x i)) :
    L p x i+u ∈ strip p x l ↔ i = l ∧ u ∈ lane p x l := by
  constructor
  · intro hh
    have ha : L p x i+u-L p x l ∈ lane p x l :=
      ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
    have hb := cell_piece (p:=p) (situated h.broad ha)
    rw [add_sub_cancel] at hb
    have he := piece_unique h.pos (cell_piece hu) hb (h.valid.2.2 i).1 (h.valid.2.2 l).1
    subst i
    rw [add_sub_cancel_left] at ha
    exact ⟨rfl,ha⟩
  rintro ⟨rfl,hh⟩
  exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

end Firth
end Riding
end Defect
end PMix.Fixed
