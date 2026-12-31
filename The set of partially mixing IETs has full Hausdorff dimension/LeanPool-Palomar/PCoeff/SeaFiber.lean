module

public import PCoeff.SeaMove

/-! # Bounding the volume of one failed column section -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}


omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem fiber (Z : Floor W p x z d P) (hm : Measurable (Function.uncurry P))
    (hu : u ∈ Ico 0 (x i)) (he : ∀ r ∈ E, Here p z i r ∧ cell P p x z i u r ∈ miss W s t) :
    volume.real E ≤ volume.real {a | (u,a) ∈ (Defect.cell Z hm i).pull (miss W s t)} := by
  let F := {a | (u,a) ∈ (Defect.cell Z hm i).pull (miss W s t)}
  have hf : volume F ≠ ∞ :=
    measure_ne_top_of_subset (show F ⊆ Ico 0 (height p z i) from fun _ h ↦ h.1.2)
      measure_Ico_lt_top.ne
  have hh : E ⊆ (fun a ↦ a+L p z i) ⁻¹' F := by
    intro a ha
    change a + L p z i ∈ F
    rw [add_comm]
    have ht := (he _ ha).1
    rw [Here,← height_roof] at ht
    exact ⟨⟨hu,ht⟩,(he _ ha).2⟩
  have h₁ := measureReal_mono (μ:=volume) hh (by rwa [measure_preimage_add_right])
  rw [measureReal_def,measureReal_def,measure_preimage_add_right] at h₁
  exact h₁

end Sea
end Riding
end Defect
end PMix.Fixed
