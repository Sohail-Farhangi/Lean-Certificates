module

public import PCoeff.FirthCut

/-! # An equal displacement remains equal in the restricted coordinates -/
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


theorem identical (hp : p.Valid) (hx : Independent x)
    (he : p.jump x ⬝ᵥ vector U = p.jump x ⬝ᵥ vector V) (f : Fin k → ℝ) :
    p.jump f ⬝ᵥ vector U = p.jump f ⬝ᵥ vector V := by
  rw [Arc.dual hp,Arc.dual hp,dotProduct_comm _ x,dotProduct_comm _ x] at he
  have hh := read_grid hx (grid_height p (vector_grid _)) (grid_height p (vector_grid _)) he
  rw [Arc.dual hp,Arc.dual hp,hh]

theorem strip_width (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) :
    volume.real (strip p x l) = |p.jump x l| := by
  rw [strip,measureReal_def,Real.volume_Ico,add_sub_cancel_left,ENNReal.toReal_ofReal (abs_nonneg _)]

theorem Cut.split_length (h : Cut p x l G S) :
    share G (strip p x l) + loss p x l G = |p.jump x l| := by
  have hI : volume (strip p x l) ≠ ∞ := measure_Ico_lt_top.ne
  have hd : Disjoint (G ∩ strip p x l) (strip p x l \ G) :=
    Set.disjoint_left.mpr fun _ hu hv ↦ hv.2 hu.1
  rw [share,loss,← measureReal_union hd (measurableSet_Ico.inter h.source.compl)
    (measure_ne_top_of_subset inter_subset_right hI) (measure_ne_top_of_subset sdiff_subset hI),
    inter_comm,inter_union_sdiff,strip_width]

end Firth
end Riding
end Defect
end PMix.Fixed
