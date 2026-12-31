module

public import PCoeff.AxisTransport
public import PCoeff.AxisRoute

/-! # Scaling of the two vertical acceptance lengths -/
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

open Plume
variable {P : Plan k}

variable {F : ℝ → Set (Joint k)}

open Dock Defect.Riding.Barrier

theorem upstairs (ht : 0 < t) (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) (C : List (Fin k)) :
    volume.real (upperSet p (t • z) i j C) = t * volume.real (upperSet p z i j C) := by
  apply transport ht
  intro y
  simp only [upperSet,L,mem_inter_iff,mem_Ico,mem_ofPred_eq,position_smul,
    route_mul ht,mul_nonneg_iff_of_pos_left ht,mul_lt_mul_iff_right₀ ht]

theorem downstairs (ht : 0 < t) (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) (C : List (Fin k)) :
    volume.real (lowerSet p (t • z) i j C) = t * volume.real (lowerSet p z i j C) := by
  apply transport ht
  intro y
  simp only [lowerSet,PMix.Zip.R,mem_inter_iff,mem_Ico,mem_ofPred_eq,position_smul,
    bot_mul ht,mul_le_mul_iff_right₀ ht,show t*y < 0 ↔ y < 0 by
      rw [← not_le,←not_le (a:=0) (b:=y),mul_nonneg_iff_of_pos_left ht]]

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
