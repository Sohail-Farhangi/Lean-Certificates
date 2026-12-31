module

public import PCoeff.StraitCharge
public import PCoeff.AltoReady

/-! # Recurrent visits give an exactly invariant set -/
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


namespace Ria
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


def returning (T : ℝ → ℝ) (D : Set ℝ) := {a | ∃ᶠ n : ℕ in atTop, T^[n] a ∈ D}

theorem returning_meas (hT : Measurable T) (hD : MeasurableSet D) :
    MeasurableSet (returning T D) := by
  have he : returning T D = ⋂ n : ℕ, ⋃ m ≥ n, T^[m] ⁻¹' D := by
    ext a
    simp [returning,frequently_atTop]
  rw [he]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.iUnion fun _ ↦ hD.preimage (hT.iterate m)

theorem returning_iff : a ∈ returning T D ↔ T a ∈ returning T D := by
  simp only [returning,mem_ofPred_eq,frequently_atTop]
  constructor
  · intro h n
    obtain ⟨m,hm,ha⟩ := h (n+1)
    cases m with
    | zero => omega
    | succ m => exact ⟨m,by omega,by rwa [Function.iterate_succ_apply] at ha⟩
  intro h n
  obtain ⟨m,hm,ha⟩ := h n
  exact ⟨m+1,by omega,by rwa [Function.iterate_succ_apply]⟩


theorem recurrence {ν : Measure ℝ} [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν)
    (hD : MeasurableSet D) : ν (D ∩ returning T D) = ν D := by
  let F := ⋃ n : ℕ, T^[n] ⁻¹' D
  have hm : MeasurableSet F :=
    MeasurableSet.iUnion fun n ↦ hD.preimage (hT.measurable.iterate n)
  have h : ∀ᵐ a ∂ν, ∀ n : ℕ, (a ∈ T^[n] ⁻¹' F) = (a ∈ F) := by
    apply ae_all_iff.mpr
    intro n
    have hs : T^[n] ⁻¹' F ⊆ F := by
      intro a ha
      obtain ⟨m,hm⟩ := mem_iUnion.mp (show T^[n] a ∈ F from ha)
      exact mem_iUnion.mpr ⟨m+n,by simpa only [mem_preimage,Function.iterate_add_apply] using hm⟩
    exact ae_eq_of_subset_of_measure_ge hs
      ((hT.iterate n).measure_preimage hm.nullMeasurableSet).ge
      (hm.preimage (hT.measurable.iterate n)).nullMeasurableSet (measure_ne_top ν F)
  apply measure_congr
  filter_upwards [h] with a ha
  apply propext
  refine ⟨fun h ↦ h.1,fun hd ↦ ⟨hd,?_⟩⟩
  apply frequently_atTop.mpr
  intro n
  have he : T^[n] a ∈ F := (ha n).mpr (show a ∈ F from mem_iUnion.mpr ⟨0,hd⟩)
  obtain ⟨m,hh⟩ := mem_iUnion.mp he
  exact ⟨m+n,by omega,by rw [Function.iterate_add_apply]; exact hh⟩

theorem full_return (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hD : MeasurableSet D) (hd : D ⊆ PMix.Rauzy.base x) :
    share (returning (p.iet x) D) D = volume.real D := by
  have : IsFiniteMeasure (volume.restrict (PMix.Rauzy.base x)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
  have hG := returning_meas (Order.measurable_iet p x) hD
  have h : volume.restrict (PMix.Rauzy.base x) (D ∩ returning (p.iet x) D) =
      volume.restrict (PMix.Rauzy.base x) D :=
    recurrence (Mosaic.raw_preserves hp hx) hD
  rw [Measure.restrict_apply (hD.inter hG),Measure.restrict_apply hD,
    inter_eq_left.mpr hd,inter_eq_left.mpr (inter_subset_left.trans hd),inter_comm] at h
  exact congrArg ENNReal.toReal h

end Ria
end Riding
end Defect
end PMix.Fixed
