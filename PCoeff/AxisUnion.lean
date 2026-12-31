module

public import PCoeff.AxisComplement
public import PCoeff.AxisSides

/-! # Building route tests from Boolean conditions -/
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

theorem Clip.union (h : Clip K η γ J₁) (g : Clip K η γ J₂) (sl : Slice K η) :
    Clip K η γ (fun b ↦ J₁ b ∪ J₂ b) := by
  refine Clip.congr (Clip.compl (Clip.inter (h.compl sl) (g.compl sl)) sl) ?_
  intro b y; simp only [mem_compl_iff,mem_inter_iff,mem_union]; tauto

theorem Clip.truth (K η : ℝ) (γ : ℝ → Ω) : Clip K η γ (fun _ ↦ univ) := by
  intro G hg
  simpa only [inter_univ] using hg

theorem Clip.pure (sl : Slice K η) (γ : ℝ → Ω) (b : Prop) :
    Clip K η γ (fun _ ↦ {_y | b}) := by
  by_cases h : b
  · simp [h]
  exact Clip.congr (Clip.compl (Clip.truth K η γ) sl) fun _ _ ↦ by simp [h]

theorem Clip.and {U V : Ω → ℝ → Prop} (h : Clip K η γ (fun b ↦ {y | U b y}))
    (g : Clip K η γ (fun b ↦ {y | V b y})) :
    Clip K η γ (fun b ↦ {y | U b y ∧ V b y}) := h.inter g

theorem Clip.or {U V : Ω → ℝ → Prop} (h : Clip K η γ (fun b ↦ {y | U b y}))
    (g : Clip K η γ (fun b ↦ {y | V b y})) (sl : Slice K η) :
    Clip K η γ (fun b ↦ {y | U b y ∨ V b y}) := h.union g sl

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
