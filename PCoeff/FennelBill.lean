module

public import PCoeff.FennelPrepared

/-! # Exceptional length lost on the two copies -/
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


namespace Fennel
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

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


include hm in
theorem measurable_bad (W : Axes μ) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (s t : ℝ) :
    MeasurableSet (bad W P p x l s t) :=
  (Dune.open_meas (hm:=hm) W s t 1).compl.inter measurableSet_Ico

include hm in
theorem measurable_selected (W : Axes μ) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (s t : ℝ) :
    MeasurableSet (selected W P p x l s t) := by
  have h := measurable_bad (hm:=hm) W p x l s t
  exact measurableSet_Ico.inter (h.union (h.preimage (measurable_id.add_const _))).compl

theorem bill (Z : Floor W p x z d P) (hA : Calibrated Z hm K)
    (hK : 0 ≤ K) (he : error W s t ≤ e) (l : Fin k) :
    volume.real (Dell.rim p x l \ selected W P p x l s t)*height p z l ≤ 4*K*e := by
  have hf : volume (bad W P p x l s t) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right measure_Ico_lt_top.ne
  have hh := copied (E:=Dell.rim p x l \ selected W P p x l s t)
    (g:=-|p.jump x l|) (fun _ ha ↦ by
      by_contra h
      exact ha.2 ⟨ha.1,h⟩) (measurable_bad (hm:=hm) W p x l s t) hf
  have hb := Dune.marked Z hA hK l s t 1
  rw [Nat.cast_one,one_mul] at hb
  unfold bad at hh
  unfold share at hb
  linarith only [mul_le_mul_of_nonneg_right hh (Z.high l).le,hb,mul_le_mul_of_nonneg_left he hK]

end Fennel
end Riding
end Defect
end PMix.Fixed
