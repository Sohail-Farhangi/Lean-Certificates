module

public import PCoeff.AxisStep
public import PCoeff.AxisFinite

/-! # A horizontal itinerary of any fixed length -/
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


theorem itinerary (sl : Slice K η) (hz : Forms K η γ Z₁) (h : Form K η γ H)
    (p : Rows (Fin k)) (i j : Fin k) (W : List (Fin k)) :
    Clip K η γ (fun b ↦ {y | Sail p (Z₁ b) i (y+H b) W j}) := by
  induction W generalizing H i with
  | nil =>
    refine @Clip.congr _ _ _ _ _ _ _ (Clip.pure sl γ (i=j)) ?_
    intro b y
    simp only [mem_ofPred_eq]
    constructor
    · rintro rfl; constructor
    intro hs; cases hs; rfl
  | cons n W ih =>
    refine @Clip.congr _ _ _ _ _ _ _ (Clip.inter (Clip.pure sl γ (i=n)) (Clip.any
      (R:=fun o b y ↦ Next p (Z₁ b) i o (y+H b) ∧
        Sail p (Z₁ b) o (y+(H b-Z₁ b i)) W j)
      sl (fun o ↦ Clip.inter (advance sl hz h p i o) (ih (h.sub (hz i)) o)))) ?_
    intro b y
    simp only [mem_inter_iff,mem_ofPred_eq,← add_sub_assoc]
    constructor
    · rintro ⟨rfl,o,hn,hs⟩; exact Sail.step hn hs
    intro hs
    cases hs with
    | step hn ht => exact ⟨rfl,_,hn,ht⟩

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
