module

public import PCoeff.HingeCore
public import PCoeff.TwinHit

/-! # Paying the single thin-label charge at the original section -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}

open Prism.Hinge
variable {w : Fin k} {R δ : ℝ} {D E : Port r A J p}

open Prism
variable {B σ T : ℝ}


open Mosaic Edge

theorem loop_above (C : Return.Cut r A J) (hs : Standard r) (L : Loop p i w)
    (h : Walk r l p) (hw : Widths l x y) (hz : z ∈ inlet r A) (hs' : Simple p)
    (hn : w ≠ j) (hx : ∀ m, m ≠ j → y i ≤ y m) (he : ∀ m, y i ≤ x m)
    (ha : (1-u)*pairing (row p) y (undo l z) ≤
      core i w y (undo l z) - |undo l z j| * y i) :
    Above r x z (product ℝ l *ᵥ Order.atom w) (1-u) := by
  have hh := inlet_source hz
  have hc := (source_base C hs hh).1
  have ht (m) : 0 < height p (undo l z) m :=
    ((fee_pos C).trans_le (source_floor C hs hh m)).trans_le (height_mono h hs.1 hc m)
  have hb := L.estimate h hs.1 hw hs' ht (by rwa [cancel h]) hn hx
  rw [cancel h] at hb
  have hy := (h.width_iff.mp hw).1 i
  have hg : gap (-y i) y j ≤ y i := by
    rw [gap,abs_neg,abs_of_pos hy]
    exact sub_le_self _ (le_min ((h.width_iff.mp hw).1 j).le hy.le)
  have hi : Order.atom w = Pi.single w (1:ℝ) := (atom_vec w).symm.trans
    (Traverse.Region.vector_one w)
  have H := atom_jump h hs.1 (h.width_iff.mp hw).2 w
  rw [Above,H,L.jump,abs_neg,abs_of_pos hy,hi]
  refine ⟨he,?_⟩
  have hm := (neg_le_abs _).trans (hb.trans (mul_le_mul_of_nonneg_left hg (abs_nonneg _)))
  change (1-u)*(height p (undo l z) ⬝ᵥ y) ≤ _ at ha
  rw [← transport_area h hs.1,← (h.width_iff.mp hw).2] at ha
  linarith only [hm,ha]

end Dock
end PMix.Fixed
