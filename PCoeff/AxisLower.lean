module

public import PCoeff.AxisBrief

/-! # Volumes of lower tests, with both branches at the height cutoff -/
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
open Defect.Riding PMix.Zip
variable {Z₁ X₁ : Ω → Fin k → ℝ}

open Defect.Riding.Barrier


theorem lower (sl : Slice K η) (hz : Forms K η γ Z₁)
    (he : End p i B C) (j : Fin k) :
    Form K η γ (fun b ↦ volume.real (lowerSet p (Z₁ b) i j C)) := by
  have hh := (hz.high p) i
  have h : Clip K η γ (fun b ↦ {y | Bot p (Z₁ b) i j C y}) := by
    have ht : Clip K η γ (fun b ↦ {y | 0 ≤ y + height p (Z₁ b) i}) := by
      refine @Clip.congr _ _ _ _ _ _ _ (above sl hh.neg) ?_
      intro b y
      simp only [mem_Ici,mem_ofPred_eq]
      constructor <;> intro <;> linarith
    refine @Clip.congr _ _ _ _ _ _ _ (Clip.ite
      (A:=fun b y ↦ 0 ≤ y + height p (Z₁ b) i)
      (U:=fun b y ↦ brief p (Z₁ b) i (y + -PMix.Zip.R p (Z₁ b) i) j (crossVector p i j))
      (V:=fun b y ↦ brief p (Z₁ b) j (y + (height p (Z₁ b) i - PMix.Zip.R p (Z₁ b) j))
        j (vector C))
      sl ht (brief_cut sl hz (hz.right p i).neg p i j _)
      (brief_cut sl hz (hh.sub (hz.right p j)) p j j _)) ?_
    intro b y
    simp only [mem_ofPred_eq,bot_brief he,sub_eq_add_neg,add_assoc]
  exact (h.read sl).test (hz.right p j) (scalar ..)

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
