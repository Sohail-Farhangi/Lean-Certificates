module

public import PCoeff.RayBetween
public import PCoeff.HingeCount

/-! # A fan signal forces growth of the path product in either orientation -/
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

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Anchor
variable (h : Anchor p)

open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))} {D : Port p E J h.chart.val}


def Paid (D : Port p E J h.chart.val) (R : ℝ) :=
  ∃ x z, x ∈ raw (marked E J D.gap.val) ∧ z ∈ inlet p E ∧
    0 < ∑ j, direct h.side (undo D.start z) j ∧
    Real.exp R * Speed.length D.start * undo D.start x h.i ≤
      tick D.start h.w * undo D.start x h.w

theorem paid (D : Port p E J h.chart.val) (K : Return.Cut p E J) (hs : Standard p)
    (hδ : Real.exp R * δ ≤ collar k * (Speed.length E)⁻¹)
    (hz : z ∈ inlet p E) (ha : (x,z) ∈ D.event (h.lower δ Q u)) :
    h.Paid D R := by
  have hw := (D.left.width_iff.mp (D.widths K ha.1)).1 h.w
  let q := h.chart.val
  let Z := undo D.start z
  have ht : collar k * total (face h.side q) (direct h.side Z) <
      height (face h.side q) (direct h.side Z) h.w := ha.2.1.2.2.1
  rw [total_eq,face_height,← total_eq] at ht
  have hx : undo D.start x h.i ≤ δ * undo D.start x h.w := ha.2.1.2.2.2
  have h₂ := (mul_le_mul_of_nonneg_left hx (Real.exp_pos R).le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hδ hw.le :
      Real.exp R * (δ * undo D.start x h.w) ≤ collar k * (Speed.length E)⁻¹ * undo D.start x h.w)
  have hh := (mul_le_mul_of_nonneg_left (after_floor K hs D.left (inlet_source hz))
    (collar_pos k).le).trans (ht.le.trans (after_high K hs D.left (inlet_source hz) h.w))
  have : NeZero k := K.ne
  refine ⟨x,z,ha.1,hz,ha.2.1.2.1,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hh hw.le,
    mul_le_mul_of_nonneg_right h₂ (Speed.length_pos D.start).le]

theorem gain (hl : Walk h.chart.val l h.chart.val) (hn : l ≠ [])
    (hw : Widths l x y) (hz : product ℝ l *ᵥ z ∈ cone h.chart.val)
    (hs : 0 < ∑ j, direct h.side z j) (M : List (Arrow (Fin k))) :
    Speed.final M 1 h.w * (x h.w - x h.i) ≤
      (Speed.length (M++l) - Speed.length M) * x h.i := by
  have hn' : trace h.side l ≠ [] := by
    cases he : h.side <;> simp [trace,hn]
  have ht := h.fan.toLoop.paid (face_walk _ hl) hn' (trace_widths _ hl hw)
    (face_rear _ hz) hs M
  have he : Speed.length (M++trace h.side l) = Speed.length (M++l) := by
    simp only [Speed.length,Speed.final,product_append,trace_matrix]
  rwa [he] at ht

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
