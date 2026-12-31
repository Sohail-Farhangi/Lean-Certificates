module

public import PCoeff.DikeSpill

/-! # Two pieces together and their images -/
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
variable {m : Fin k} {g e : ℝ}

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


namespace Dike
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

open Weir
variable {ε : ℝ}

open Dell Dune

open Fennel
variable {A₀ B₁ C₁ : Set ℝ}


def duo (B : List (Fin k)) (x : Fin k → ℝ) (l m : Fin k) :=
  piece B x l ∪ piece B x m

theorem duo_meas (B : List (Fin k)) (x : Fin k → ℝ) (l m : Fin k) :
    MeasurableSet (duo B x l m) := measurableSet_Ico.union measurableSet_Ico

theorem size (hp : p.Valid) (hx : ∀ i, 0 < x i) (hn : l ≠ m) :
    volume.real (duo p.top x l m) = x l+x m := by
  have hd : Disjoint (piece p.top x l) (piece p.top x m) := disjoint_left.mpr fun _ ha hb ↦
    hn (piece_unique hx ha hb (hp.2.2 l).1 (hp.2.2 m).1)
  rw [duo,measureReal_union hd measurableSet_Ico measure_Ico_lt_top.ne measure_Ico_lt_top.ne]
  simp [piece,Real.volume_real_Ico,(hx l).le,(hx m).le]

theorem single (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : a ∈ piece p.top x i) :
    p.iet x a ∈ piece p.bottom x i := by
  have hu : a-L p x i ∈ Ico 0 (x i) := ⟨sub_nonneg.mpr ha.1,by linarith only [ha.2]⟩
  have hh := hp.iet_offset hx i hu
  rw [add_sub_cancel] at hh
  rw [hh]
  exact ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩

theorem carry (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : a ∈ duo p.top x l m) :
    p.iet x a ∈ duo p.bottom x l m := ha.imp (single hp hx) (single hp hx)

theorem exterior (hp : p.Valid) (hx : ∀ i, 0 < x i) (hl : l ≠ j) (hm : m ≠ j) :
    Disjoint (duo p.top x l m) (piece p.top x j) := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  rcases ha with h|h
  · exact hl (piece_unique hx h hb (hp.2.2 l).1 (hp.2.2 j).1)
  exact hm (piece_unique hx h hb (hp.2.2 m).1 (hp.2.2 j).1)

end Dike
end Riding
end Defect
end PMix.Fixed
