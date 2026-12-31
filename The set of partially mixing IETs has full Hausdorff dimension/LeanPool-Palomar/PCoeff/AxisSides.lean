module

public import PCoeff.AxisClip

/-! # Lower and upper clipping at variable endpoints -/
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

theorem below (sl : Slice K η) (h : Form K η γ H) :
    Clip K η γ (fun b ↦ Iio (H b)) := by
  intro G hg
  refine ⟨fun b ↦ (hg.meas b).inter measurableSet_Iio,?_⟩
  intro H₁ H₂ h₁ h₂
  have he (b) : Ico (H₁ b) (H₂ b) ∩ (G b ∩ Iio (H b)) =
      Ico (H₁ b) (min (H₂ b) (H b)) ∩ G b := by
    ext y; simp [lt_min_iff]; tauto
  simp_rw [he]
  exact hg.test h₁ (h₂.min h sl)
theorem above (sl : Slice K η) (h : Form K η γ H) :
    Clip K η γ (fun b ↦ Ici (H b)) := by
  intro G hg
  refine ⟨fun b ↦ (hg.meas b).inter measurableSet_Ici,?_⟩
  intro H₁ H₂ h₁ h₂
  have he (b) : Ico (H₁ b) (H₂ b) ∩ (G b ∩ Ici (H b)) =
      Ico (max (H₁ b) (H b)) (H₂ b) ∩ G b := by
    ext y; simp; tauto
  simp_rw [he]
  exact hg.test (h₁.max h sl) h₂

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
