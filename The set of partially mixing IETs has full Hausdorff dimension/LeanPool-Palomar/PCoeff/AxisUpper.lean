module

public import PCoeff.AxisBrief

/-! # Volumes of all upper route tests -/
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


theorem upper (sl : Slice K η) (hz : Forms K η γ Z₁)
    (hp : p.Valid) (i j : Fin k) (C : List (Fin k)) :
    Form K η γ (fun b ↦ volume.real (upperSet p (Z₁ b) i j C)) := by
  let G (b : Ω) := {y | quick p (Z₁ b) i j [] y ∨ j ∈ C ∧ quick p (Z₁ b) i i [j] y}
  have h : Clip K η γ G := Clip.union (quick_cut sl hz p i j [])
    (Clip.inter (Clip.pure sl γ (j ∈ C)) (quick_cut sl hz p i i [j])) sl
  have he (b : Ω) : upperSet p (Z₁ b) i j C = Ico 0 (L p (Z₁ b) i) ∩ G b :=
    Set.ext fun _ ↦ top_brief hp
  simp_rw [he]
  exact (h.read sl).test (scalar ..) (hz.left p i)

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
