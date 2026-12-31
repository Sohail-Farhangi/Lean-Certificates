module

public import PCoeff.FirthSeek

/-! # The pieces of orbit between cuts that miss the target -/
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

variable {T Y : ℝ → ℝ}


def keep (T Y : ℝ → ℝ) (I D : Set ℝ) :=
  (seek T (T ⁻¹' I) D ∪ seek Y I D)ᶜ

theorem keep_meas (hT : Measurable T) (hY : Measurable Y) (hI : MeasurableSet I)
    (hD : MeasurableSet D) : MeasurableSet (keep T Y I D) :=
  ((seek_meas hT (hI.preimage hT) hD).union (seek_meas hY hI hD)).compl

theorem keep_step (hT : T a = b) (hY : Y b = a) (hb : b ∉ I) :
    a ∈ keep T Y I D ↔ b ∈ keep T Y I D := by
  have ha : a ∈ seek T (T ⁻¹' I) D ↔ a ∈ D ∨ b ∈ seek T (T ⁻¹' I) D := by
    rw [seek_step,mem_preimage,hT,and_iff_right hb]
  have hy : b ∈ seek Y I D ↔ b ∈ D ∨ a ∈ seek Y I D := by
    rw [seek_step,hY,and_iff_right hb]
  have h₀ : a ∈ D → a ∈ seek Y I D := fun h ↦ seek_step.mpr (Or.inl h)
  have h₁ : b ∈ D → b ∈ seek T (T ⁻¹' I) D := fun h ↦ seek_step.mpr (Or.inl h)
  simp only [keep,mem_compl_iff,mem_union,ha,hy]
  tauto

theorem keep_miss : Disjoint (keep T Y I D) D := by
  exact disjoint_left.mpr fun _ h h' ↦ h (Or.inr (seek_step.mpr (Or.inl h')))

theorem lost : I \ keep T Y I D = I ∩ seek T (T ⁻¹' I) D := by
  ext a
  simp only [Set.mem_sdiff,keep,mem_compl_iff,mem_union,not_not,mem_inter_iff]
  refine and_congr_right fun ha ↦ ⟨?_,Or.inl⟩
  rintro (h|h)
  · exact h
  exact seek_step.mpr (Or.inl ((seek_step.mp h).resolve_right fun h ↦ h.1 ha))

end Firth
end Riding
end Defect
end PMix.Fixed
