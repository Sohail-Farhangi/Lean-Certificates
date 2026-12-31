module

public import PCoeff.AxisUpper
public import PCoeff.AxisLower
public import PCoeff.AxisOverlap
public import PCoeff.AxisDecision

/-! # A measurable polynomial description of the entire primitive score -/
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


theorem table (sl : Slice K η) (hx : Forms K η γ X₁) (hz : Forms K η γ Z₁)
    (he : End p i B C) :
    Form K η γ (fun b ↦ tableScore p (X₁ b) (Z₁ b) i C) := by
  unfold tableScore
  exact (form_sum (D:=fun j b ↦ share (piece p.bottom (X₁ b) i) (piece p.top (X₁ b) j) *
      volume.real (upperSet p (Z₁ b) i j C)) _ fun j _ ↦
       (hx.overlap sl p.bottom p.top i j).mul (upper sl hz he.valid i j C)).add
    (form_sum (D:=fun j b ↦ share (piece p.top (X₁ b) i) (piece p.bottom (X₁ b) j) *
      volume.real (lowerSet p (Z₁ b) i j C)) _ fun j _ ↦
       (hx.overlap sl p.top p.bottom i j).mul (lower sl hz he j))

theorem test (sl : Slice K η) (hx : Forms K η γ X₁) (hz : Forms K η γ Z₁)
    (he : End p i B C) (ht : Form K η γ H) :
    Decided γ (fun b ↦ Ports.loss p (X₁ b) (Z₁ b) i C ≤
      H b * (height p (Z₁ b) ⬝ᵥ X₁ b)) :=
  let area := (hz.high p).dot hx
  (area.sub (table sl hx hz he)).le (ht.mul area) sl

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
