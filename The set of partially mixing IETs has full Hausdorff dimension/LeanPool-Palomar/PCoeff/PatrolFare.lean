module

public import PCoeff.PatrolDense
public import PCoeff.PatrolSum

/-! # A set missing the column at most times has small area -/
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


variable {D : Set X}

theorem Plentiful.bound (h : Plentiful W A s t a K)
    (ha : MeasurableSet A) (hd : MeasurableSet D) (hK : 0 ≤ K) (ha' : 0 ≤ a)
    (hl : ∀ r ∈ Icc 0 t, μ.real (D ∩ W.V.move r ⁻¹' A) ≤ b) :
    a*μ.real D ≤ a*error W s t + 24*K*b := by
  obtain ⟨N,τ,hN,hτ,ht,hs⟩ := h
  let E := D \ miss W s t
  have he : MeasurableSet E := hd.diff (Defect.measurable ..)
  have hh : ∀ᵐ q ∂μ, q ∈ E → N*a ≤ 24*K*ticks W A τ q N := by
    filter_upwards [hs] with q hq
    exact fun hm ↦ hq hm.2
  have h₁ := estimate W ha he hK hτ ht hh (fun r hr ↦
    (measureReal_mono (inter_subset_inter
      (show E ⊆ D from sdiff_subset) Subset.rfl)).trans (hl r hr)) hN
  have h₂ : μ.real D ≤ μ.real (miss W s t)+μ.real E := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro q hq
    exact or_iff_not_imp_left.mpr fun hm ↦ ⟨hq,hm⟩
  unfold error
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ha']

end Patrol
end Riding
end Defect
end PMix.Fixed
