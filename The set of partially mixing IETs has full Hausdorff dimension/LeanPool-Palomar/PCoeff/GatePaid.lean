module

public import PCoeff.GateRegular
public import PCoeff.RayPaid

/-! # Dominant height times width pays for the loss of the leading label -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

namespace Site
variable (h : Site p)


def Paid (D : Port p E J h.chart.val) (R : ℝ) :=
  ∃ x z, x ∈ raw (marked E J D.gap.val) ∧ z ∈ inlet p E ∧
    0 < ∑ j, direct h.side (undo D.start z) j ∧
    ∀ o, o ≠ h.w → Real.exp R * Speed.length D.start * undo D.start x o ≤
      tick D.start h.w * undo D.start x h.w

theorem pay {F : ℝ} (hf : 0 < F) (hδ : Real.exp R * δ ≤ F)
    (ht : 0 < a) (h₀ : 0 ≤ t) (h₁ : F*s ≤ b) (hc : 0 ≤ c) (h₂ : c ≤ d)
    (h₃ : b*t ≤ δ*(c*a)) : Real.exp R * s * t ≤ d*a := by
  have ho := mul_le_mul_of_nonneg_right h₁ h₀
  apply le_of_mul_le_mul_left _ hf
  have hm : 0 ≤ c * a := mul_nonneg hc ht.le
  linarith only [mul_le_mul_of_nonneg_left (ho.trans h₃) (Real.exp_pos R).le,
    mul_le_mul_of_nonneg_right hδ hm,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ ht.le) hf.le]

theorem paid (D : Port p E J h.chart.val) (K : Return.Cut p E J) (hs : Standard p)
    (hδ : Real.exp R * δ ≤ (Speed.length E)⁻¹)
    (hz : z ∈ inlet p E) (ha : (x,z) ∈ D.event (h.lower δ Q u)) :
    h.Paid D R := by
  have hw := (D.left.width_iff.mp (D.widths K ha.1)).1
  have hh := inlet_source hz
  refine ⟨x,z,ha.1,hz,ha.2.2.1.1,?_⟩
  intro o ho
  have hc := height_nn (undo_cone D.left hs.1 (source_base K hs hh).1) h.w
  apply pay (fee_pos K) hδ (hw h.w) (hw o).le (after_floor K hs D.left hh) hc
    (after_high K hs D.left hh h.w)
  have hl : Light (face h.side h.chart.val) h.w h.after δ
      (undo D.start x) (direct h.side (undo D.start z)) := ha.2.2.1
  have he := hl.2.2 o ho
  rwa [total_eq,face_height,← total_eq] at he

end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
