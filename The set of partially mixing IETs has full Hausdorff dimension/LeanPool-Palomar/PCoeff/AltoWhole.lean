module

public import PCoeff.AltoPipeline

/-! # Two errors account for the entire exceptional set -/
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


namespace Alto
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

open Patrol Matrix
variable {J : List (Arrow (Fin k))}


theorem whole [IsProbabilityMeasure μ] (hh : ∀ᵐ q ∂μ, q ∉ miss W s t → W.V.move t q ∉ miss W s t →
    q ∈ A) : 1 ≤ 2*error W s t + μ.real A := by
  let G := miss W s t ∪ W.V.move t ⁻¹' miss W s t
  have hs : (Set.univ : Set X) ≤ᵐ[μ] G ∪ A := by
    filter_upwards [hh] with q hq
    intro _
    rw [Set.mem_union]
    refine or_iff_not_imp_left.mpr fun hg ↦ ?_
    exact hq (fun h ↦ hg (Or.inl h)) (fun h ↦ hg (Or.inr h))
  have hl : μ.real (Set.univ : Set X) ≤ μ.real (G ∪ A) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hs)
  rw [probReal_univ] at hl
  refine hl.trans ((measureReal_union_le G A).trans (add_le_add ?_ le_rfl))
  rw [two_mul]
  refine (measureReal_union_le _ _).trans_eq ?_
  rw [(W.ver t).measureReal_preimage (Defect.measurable W s t).nullMeasurableSet]
  rfl

end Alto
end Riding
end Defect
end PMix.Fixed
