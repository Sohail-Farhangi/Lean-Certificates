module

public import PCoeff.MistSums

/-! # Both conserved prefix sums on an arbitrary induction path -/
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


theorem heads_common (he : Step p e r) (hp : p.Valid) (hs : WidthStep e x Y)
    (hn : A.Nodup) (ha : ∀ j, j ∈ A) (w : Fin k) (l : List (Arrow (Fin k))) (s d : ℝ) :
    heads (good p x (pole (e::l) w) s) A Y d = heads (good r Y (pole l w) s) A Y d :=
  Finset.sum_congr rfl fun i _ ↦ left_congr (fun t ht ↦ cross_cut he hp hs w l s t
    (piece_subset_base hn ha (he.width_iff.mp hs).1 i ht)) _

theorem conserve (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hj : q.jump X w = -d) (hd : 0 < d) (hl : 2*d < X w) :
    heads (good p x (pole l w) (-d)) p.top x d =
      heads (good q X (Pi.single w 1) (-d)) q.top X d ∧
    heads (good p x (pole l w) (-d)) p.bottom x d =
      heads (good q X (Pi.single w 1) (-d)) q.bottom X d := by
  induction h generalizing x with
  | nil =>
    rw [hw.2]
    simp only [pole,product,List.map_nil,List.prod_nil,one_mulVec,and_self]
  | @cons p e r l q he h ih =>
    obtain ⟨Y,hs,hw⟩ := hw
    have hr := he.valid hp
    have ht := ih hr (hf.after (.cons he (.nil _))) hw hj
    have hm := (copies he h hp hf hs hw hj hd hl).sums he hp hs (meas_good ..)
    rw [heads_common he hp hs hr.1 (fun j ↦ (hr.2.2 j).1),
      heads_common he hp hs hr.2.1 (fun j ↦ (hr.2.2 j).2)] at hm
    exact ⟨hm.1.trans ht.1,hm.2.trans ht.2⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
