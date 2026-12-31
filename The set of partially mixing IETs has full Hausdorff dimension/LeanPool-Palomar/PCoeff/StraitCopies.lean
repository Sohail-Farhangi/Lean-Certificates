module

public import PCoeff.StraitSetting
public import PCoeff.IntegerBox

/-! # Exceptional offsets throughout a column -/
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


namespace Strait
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


def shaded (b g : ℝ) (E : Set ℝ) :=
  Ico (0:ℝ) b ∩ ⋃ m ∈ integers (b/|g|), (· + (m:ℝ)*g) ⁻¹' E

theorem shaded_meas (b g : ℝ) (hE : MeasurableSet E) : MeasurableSet (shaded b g E) :=
  measurableSet_Ico.inter ((integers _).measurableSet_biUnion fun _ _ ↦
    hE.preimage (measurable_id'.add_const _))

theorem shaded_size (hg : 0 < |g|) (hb : |g| ≤ b) (ht : volume E ≠ ∞) :
    volume.real (shaded b g E) ≤ 5*(b/|g|)*volume.real E := by
  let F (m : ℤ) := Ico (0:ℝ) b ∩ (· + (m:ℝ)*g) ⁻¹' E
  have he : shaded b g E = ⋃ m ∈ integers (b/|g|), F m := by
    simp only [shaded,F,inter_iUnion]
  rw [he]
  refine (measureReal_biUnion_finset_le _ F).trans ?_
  have h₀ (m : ℤ) : volume.real (F m) ≤ volume.real E := by
    have h : volume ((· + (m:ℝ)*g) ⁻¹' E) = volume E := measure_preimage_add_right ..
    rw [measureReal_def,measureReal_def,← h]
    exact ENNReal.toReal_mono (h.symm ▸ ht) (measure_mono inter_subset_right)
  refine (Finset.sum_le_sum (fun m _ ↦ h₀ m)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (integers_count ((le_div_iff₀ hg).mpr (by simpa using hb))) measureReal_nonneg

end Strait
end Riding
end Defect
end PMix.Fixed
