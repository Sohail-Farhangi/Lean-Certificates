module

public import PCoeff.PatrolReverse

/-! # Choosing a clean link with a prescribed target set -/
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


namespace Patrol
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

variable {D E F₁ : Set X}


theorem Plentiful.clean (h : Plentiful W A s t a K)
    (ha : MeasurableSet A) (hd : MeasurableSet D) (hf : MeasurableSet F₁)
    (hK : 0 ≤ K) (ha' : 0 ≤ a)
    (hl : a*error W s t + 24*K*(μ.real E + μ.real F₁) < a*μ.real D) :
    ∃ r ∈ Icc 0 t, ∃ q ∈ A, q ∉ E ∧ W.V.move r q ∈ D ∧ W.V.move r q ∉ F₁ := by
  by_contra! hn
  apply hl.not_ge
  refine h.reverse ha hd hK ha' fun r hr ↦ ?_
  have he : A ∩ W.V.move r ⁻¹' D ⊆ E ∪ W.V.move r ⁻¹' F₁ := by
    rintro q ⟨hq,hu⟩
    exact or_iff_not_imp_left.mpr fun hh ↦ hn r hr q hq hh hu
  refine (measureReal_mono he).trans ((measureReal_union_le ..).trans_eq ?_)
  rw [(W.ver r).measureReal_preimage hf.nullMeasurableSet]

end Patrol
end Riding
end Defect
end PMix.Fixed
