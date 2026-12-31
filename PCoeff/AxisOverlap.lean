module

public import PCoeff.AxisFlags

/-! # Overlaps of horizontal intervals and the rescaling parameter -/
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


theorem Forms.overlap (hx : Forms K η γ X₁) (sl : Slice K η)
    (A B : List (Fin k)) (i j : Fin k) :
    Form K η γ (fun b ↦ share (piece A (X₁ b) i) (piece B (X₁ b) j)) := by
  have hi := hx.linear (readFlag A i)
  have hj := hx.linear (readFlag B j)
  simp only [share,piece,Ico_inter_Ico,Real.volume_real_Ico]
  exact (((hi.add (hx i)).min (hj.add (hx j)) sl).sub (hi.max hj sl)).max (scalar ..) sl

theorem parameter (sl : Slice K η) : Poly K η (fun u ↦ u) := by
  refine (((width_poly K η).mul (tilt_poly K η)).mul (const K η K⁻¹)).congr ?_
  filter_upwards [unit_small] with u hu
  change width η u * (K*u / width η u) * K⁻¹ = u
  rw [mul_div_cancel₀ _ (width_pos η hu.1).ne']
  field_simp [sl.pos.ne']

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
