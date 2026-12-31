module

public import PCoeff.AxisForm

/-! # A calculus of measurable height sets -/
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

structure Readable (K η : ℝ) (γ : ℝ → Ω) (J : Ω → Set ℝ) : Prop where
  meas : ∀ b, MeasurableSet (J b)
  test : ∀ {H₁ H₂ : Ω → ℝ}, Form K η γ H₁ → Form K η γ H₂ →
    Form K η γ (fun b ↦ volume.real (Ico (H₁ b) (H₂ b) ∩ J b))

def Clip (K η : ℝ) (γ : ℝ → Ω) (J : Ω → Set ℝ) :=
  ∀ {G : Ω → Set ℝ}, Readable K η γ G → Readable K η γ (fun b ↦ G b ∩ J b)

theorem base (sl : Slice K η) (γ : ℝ → Ω) :
    Readable K η γ (fun _ ↦ univ) := by
  refine ⟨fun _ ↦ MeasurableSet.univ,?_⟩
  intro H₁ H₂ h₁ h₂
  simp only [inter_univ,Real.volume_real_Ico]
  exact (h₂.sub h₁).max (scalar ..) sl

theorem Clip.read (h : Clip K η γ J) (sl : Slice K η) :
    Readable K η γ J := by
  simpa only [univ_inter] using h (base sl γ)

theorem Clip.inter (h : Clip K η γ J₁) (g : Clip K η γ J₂) :
    Clip K η γ (fun b ↦ J₁ b ∩ J₂ b) := by
  intro G hg
  simpa only [inter_assoc] using g (h hg)

theorem Clip.congr (h : Clip K η γ J₁) (he : ∀ b y, y ∈ J₁ b ↔ y ∈ J₂ b) :
    Clip K η γ J₂ := (show J₁ = J₂ from funext fun b ↦ Set.ext (he b)) ▸ h

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
