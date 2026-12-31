module

public import PCoeff.AxisKey

/-! # Transporting lengths of route acceptance sets -/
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

theorem transport (ht : 0 < t) {G₁ G₂ : Set ℝ}
    (h : ∀ y, t*y ∈ G₂ ↔ y ∈ G₁) :
    volume.real G₂ = t * volume.real G₁ := by
  have he : G₂ = (fun y ↦ t⁻¹*y) ⁻¹' G₁ := by
    ext y
    rw [mem_preimage,← h,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
  rw [measureReal_def,he,Real.volume_preimage_mul_left (inv_ne_zero ht.ne'),
    inv_inv,abs_of_pos ht,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.le,measureReal_def]

theorem share_mul (hs : 0 < s) (A B : List (Fin k)) (i j : Fin k) :
    share (piece A (s • x) i) (piece B (s • x) j) =
      s * share (piece A x i) (piece B x j) := by
  apply transport hs
  intro y
  simp only [piece,mem_inter_iff,mem_Ico,position_smul,Pi.smul_apply,smul_eq_mul,
    ← mul_add,mul_le_mul_iff_right₀ hs,mul_lt_mul_iff_right₀ hs]

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
