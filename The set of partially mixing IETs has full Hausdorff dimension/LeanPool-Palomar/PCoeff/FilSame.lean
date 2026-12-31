module

public import PCoeff.FilFront

/-! # Agreement for every prefix below an untruncated winner -/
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


theorem Copies.shrink (hc : Copies p e x Y d G) (h : Cuts p r e x Y)
    (hw : d ≤ Y e.winner) (ht : t ≤ d) :
    Copies p e x Y t G := by
  intro a ha
  have hu := h.win_tail
  have hm : ∑ j, Y j ≤ a := ha.1
  rw [hc a ha,and_iff_right (by linarith only [hu,hw,hm] :
    position (p.winning e.side) x e.winner + d ≤ a),
    and_iff_right (by linarith only [hu,hw,ht,hm] :
    position (p.winning e.side) x e.winner + t ≤ a)]

theorem unchanged (he : Step p e r) (h : Walk r l q) (hp : p.Valid) (hf : Start p)
    (hs : WidthStep e x Y) (hw : Widths l Y X) (hj : q.jump X w = -d)
    (hd : 0 < d) (hl : 2*d < X w) (ht : t ≤ d) (hb : d ≤ Y e.winner) (i : Fin k) :
    headMass (good p x (pole (e::l) w) (-d)) p.top x i t =
      headMass (good r Y (pole l w) (-d)) r.top Y i t ∧
    headMass (good p x (pole (e::l) w) (-d)) p.bottom x i t =
      headMass (good r Y (pole l w) (-d)) r.bottom Y i t := by
  have hc := (copies he h hp hf hs hw hj hd hl).shrink (he.cuts hp hs) hb ht
  have hr := he.valid hp
  have hy := (he.width_iff.mp hs).1
  have ha := hc.both he hp hs (meas_good ..) (ht.trans hb) i
  have hg {u} (hu : u ∈ base Y) := cross_cut he hp hs w l (-d) u hu
  exact ⟨ha.1.trans (left_congr (fun _ hu ↦ hg
    (piece_subset_base hr.1 (fun j ↦ (hr.2.2 j).1) hy i hu)) _),
    ha.2.trans (left_congr (fun _ hu ↦ hg
    (piece_subset_base hr.2.1 (fun j ↦ (hr.2.2 j).2) hy i hu)) _)⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
