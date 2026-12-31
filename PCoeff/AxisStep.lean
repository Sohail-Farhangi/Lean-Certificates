module

public import PCoeff.AxisUnion
public import PCoeff.AxisFlags

/-! # The entry and transition threshold tests -/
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


theorem here (sl : Slice K η) (hz : Forms K η γ Z₁) (h : Form K η γ H)
    (p : Rows (Fin k)) (i : Fin k) :
    Clip K η γ (fun b ↦ {y | Here p (Z₁ b) i (y+H b)}) := by
  let B (b) := L p (Z₁ b) i + H b
  have hb : Form K η γ B := (hz.left p i).add h
  refine @Clip.congr _ _ _ _ _ _ _ (Clip.inter (above sl hb.neg)
    (below sl (((hz.high p) i).sub hb))) ?_
  intro b y
  simp only [mem_inter_iff,mem_Ici,mem_Iio,mem_ofPred_eq,Here,mem_Ico,B,Defect.height_roof]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem advance (sl : Slice K η) (hz : Forms K η γ Z₁) (h : Form K η γ H)
    (p : Rows (Fin k)) (i j : Fin k) :
    Clip K η γ (fun b ↦ {y | Next p (Z₁ b) i j (y+H b)}) := by
  have hc := (hz i).sub h
  refine @Clip.congr _ _ _ _ _ _ _ (Clip.union
    (Clip.inter (above sl hc) (Clip.pure sl γ (After p.bottom i j)))
    (Clip.inter (below sl hc) (Clip.pure sl γ (After p.top i j ∨
      (Terminal p.top i ∧ ∃ o, Terminal p.bottom o ∧ After p.top o j)))) sl) ?_
  intro b y
  simp only [mem_inter_iff,mem_union,mem_Ici,mem_Iio,mem_ofPred_eq,Next]
  apply or_congr
  · exact and_congr_left' (by constructor <;> intro <;> linarith)
  exact and_congr_left' (by constructor <;> intro <;> linarith)

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
