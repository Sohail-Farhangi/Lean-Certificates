module

public import PCoeff.AxisUnit
public import PCoeff.AxisStrip

/-! # The primitive terminal test is a Kac event -/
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

theorem key_event (he : End p i B C) (u : ℝ) : Dock.Event (key p i C u) := by
  refine ⟨key_meas he u,?_⟩
  intro x z s t hs ht
  have hh : height p (t • z) i * (s * x i) = s*t*(height p z i * x i) := by
    rw [show height p (t • z) = t • height p z from map_smul (row p) _ _,
      Pi.smul_apply,smul_eq_mul]
    ring
  have hd : spanLen C (s • x) = s * spanLen C x := by
    rw [span_vector,span_vector,smul_dotProduct,smul_eq_mul]
  simp only [key,mem_ofPred_eq,area_scale,Pi.smul_apply,smul_eq_mul,hh,hd,
    loss_mul hs ht,← Finset.mul_sum,mul_nonneg_iff_of_pos_left ht,
    mul_pos_iff_of_pos_left hs,mul_left_comm (2:ℝ) s,mul_left_comm (2:ℝ) (s*t),
    mul_left_comm u (s*t),mul_lt_mul_iff_right₀ hs,mul_lt_mul_iff_right₀ (mul_pos hs ht),
    mul_le_mul_iff_right₀ (mul_pos hs ht)]

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
