module

public import PCoeff.AxisClip

/-! # Complements and unions via finite-window subtraction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

variable {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ} {H₁ H₂ : Ω → ℝ}
    {B₁ B₂ : Ω → Prop} {γ : ℝ → Ω}
variable {J J₁ J₂ G₁ : Ω → Set ℝ}

theorem Clip.compl (h : Clip K η γ J) (sl : Slice K η) : Clip K η γ (fun b ↦ (J b)ᶜ) := by
  intro G hg
  have hi := h hg
  refine ⟨fun b ↦ ?_,?_⟩
  · exact (hg.meas b).inter ((h.read sl).meas b).compl
  intro H₁ H₂ h₁ h₂
  have he (b) : volume.real (Ico (H₁ b) (H₂ b) ∩ (G b ∩ (J b)ᶜ)) =
      volume.real (Ico (H₁ b) (H₂ b) ∩ G b) -
      volume.real (Ico (H₁ b) (H₂ b) ∩ (G b ∩ J b)) := by
    rw [← measureReal_sdiff (inter_subset_inter_right _ inter_subset_left)
      (measurableSet_Ico.inter (hi.meas b))
      (measure_ne_top_of_subset inter_subset_left (by simp))]
    congr 1
    ext y; simp; tauto
  simp_rw [he]
  exact (hg.test h₁ h₂).sub (hi.test h₁ h₂)

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
