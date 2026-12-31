module

public import PCoeff.AxisSail

/-! # Bounded itineraries with prescribed horizontal counts -/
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


theorem brief_cut (sl : Slice K η) (hz : Forms K η γ Z₁) (h : Form K η γ H)
    (p : Rows (Fin k)) (i j : Fin k) (v : Fin k → ℝ) :
    Clip K η γ (fun b ↦ {y | brief p (Z₁ b) i (y+H b) j v}) :=
  Clip.finite (R:=fun W b y ↦ Sail p (Z₁ b) i (y+H b) W j ∧ vector W = v)
    sl (Edge.bounded_words k k) (fun W _ ↦
      Clip.inter (itinerary sl hz h p i j W) (Clip.pure sl γ (vector W = v)))

theorem quick_cut (sl : Slice K η) (hz : Forms K η γ Z₁)
    (p : Rows (Fin k)) (i j : Fin k) (W : List (Fin k)) :
    Clip K η γ (fun b ↦ {y | quick p (Z₁ b) i j W y}) := by
  have h := ((hz.high p).charge W).neg.sub (hz.left p j)
  refine @Clip.congr _ _ _ _ _ _ _ (Clip.inter (here sl hz h p j)
    (brief_cut sl hz h p j i (profile p i j W))) ?_
  intro b y
  simp only [mem_inter_iff,mem_ofPred_eq,quick,sub_eq_add_neg,add_assoc]

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
