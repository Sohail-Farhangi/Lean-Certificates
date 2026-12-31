module

public import PCoeff.MeterArea

/-! # Calibrated coordinates cover a set of full measure -/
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


namespace Meter
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}


theorem cover [StandardBorelSpace X] (hc : Calibrated Z hm K) (hk : 0 < K) :
    ∀ᵐ q ∂μ, ∃ i : Fin k, ∃ u ∈ Ico 0 (x i), ∃ y ∈ Ico 0 (height p z i),
      q = P (L p x i+u) y := by
  let S := ⋃ i, inside P p x z i (Ico 0 (x i))
  have hs : MeasurableSet S := MeasurableSet.iUnion fun i ↦ inside_meas Z hm measurableSet_Ico
    (l:=i) Subset.rfl
  have he (i : Fin k) : (Defect.cell Z hm i).pull Sᶜ = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨a,b⟩ ⟨⟨ha,hb⟩,h⟩
    exact h (mem_iUnion.mpr ⟨i,a,ha,b,hb,rfl⟩)
  have h : μ.real Sᶜ = 0 := by
    apply (mul_eq_zero.mp (show K*μ.real Sᶜ = 0 by
      rw [hc _ hs.compl]; simp [he])).resolve_left hk.ne'
  have ht : ∀ᵐ q ∂μ, q ∈ S := by
    exact (measureReal_eq_zero_iff (measure_ne_top μ Sᶜ)).mp h
  filter_upwards [ht] with q hq
  exact mem_iUnion.mp hq

end Meter
end Riding
end Defect
end PMix.Fixed
