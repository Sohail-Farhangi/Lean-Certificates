module

public import PCoeff.TwinPass
public import PCoeff.GateFirst
public import PCoeff.RayDetect

/-! # Terminal visits of sufficiently small relative gap give short periods -/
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

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


theorem narrow_label (hx : ∀ i, 0 < x i) (hn : C ≠ []) : ∃ i, x i ≤ spanLen C x := by
  cases C with
  | nil => contradiction
  | cons i C => exact ⟨i,le_add_of_nonneg_right (spanLen_nonneg C hx)⟩

theorem detects (h : Site T.row) (D : Port T.row T.L T.R h.chart.val)
    (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hδ : 0 < δ) (h₁ : δ ≤ T.eps) (h₂ : δ < T.eps * (Speed.length T.L)⁻¹ ^ 2)
    (hx : Entrance T x z) (hz : z ∈ inlet T.row T.L) (ha : (x,z) ∈ D.event (h.zone u))
    (hg : spanLen h.after (undo D.start x) ≤ δ * undo D.start x h.w) :
    (x,z) ∈ observed (test T.row T.L T.R) u := by
  obtain ⟨y,hy,rfl⟩ := D.exit T.cut hx.wide ha.1
  have hw := D.widths T.cut ha.1
  have hx' := slice_normal T.cut hx.wide
  obtain ⟨j,hj⟩ := narrow_label (D.left.width_iff.mp hw).1 h.active
  refine ⟨hz,D.block,y,hy,rfl,mem_test.mpr ⟨product ℝ D.start *ᵥ Order.atom h.w,?_,?_⟩⟩
  · exact tower_short T.cut T.standard D.left D.right D.form hy hw
      ((ht.1 _ hy).1 j) (hj.trans hg) h₂
  have hb : undo D.start (widthMap D.block y) h.w ≤ 1 := (Edge.width_mono hw h.w).trans
    ((Finset.single_le_sum (fun b _ ↦ (hx'.1 b).le) (Finset.mem_univ h.w)).trans_eq hx'.2)
  have hd := hg.trans ((mul_le_of_le_one_right hδ.le hb).trans h₁)
  have hz' : (undo D.start (widthMap D.block y),direct h.side (undo D.start z)) ∈
      Axis.key (face h.side h.chart.val) h.w h.after u := ha.2
  obtain ⟨h₀,hs,hl,_,hv⟩ := hz'
  rw [show Order.atom h.w = Pi.single h.w (1:ℝ) from
    (atom_vec h.w).symm.trans (Traverse.Region.vector_one h.w)]
  apply (hx.above_iff hk ht hr D.left hw h.layout h₀ hs hl hd).mpr
  simpa only [face_height] using hv

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
