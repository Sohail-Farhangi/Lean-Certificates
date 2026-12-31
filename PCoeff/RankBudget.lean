module

public import PCoeff.RankFaithful
public import PCoeff.RankTwo
public import PCoeff.MirrorStart
public import PCoeff.MirrorCost
public import PCoeff.MistRival

/-! # Competition at arbitrary displacements in a full-rank diagram -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}


def Budget (p : Rows (Fin k)) (x f : Fin k → ℝ) (s : ℝ) : Prop :=
  heads (good p x f s) p.top x |s| ≤ |s| ∧ heads (good p x f s) p.bottom x |s| ≤ |s|

theorem budget (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i) (hf : Prism.Faithful p) (hs : s ≠ 0)
    (f : Fin k → ℝ) : Budget p x f s := by
  unfold Budget
  rcases lt_or_gt_of_ne hs with h|h
  · have hu := faithful_bound hp hx hi hz hf (neg_pos.mpr h) f
    have hb := both_rows hp hx (neg_nonneg.mpr h.le) f
    rw [neg_neg] at hu hb
    rw [abs_of_neg h,← hb]
    exact ⟨hu,hu⟩
  have ht := Prism.Shape.valid_turn hp
  have hf' : Prism.Faithful (Prism.Shape.turn p) := by
    intro y hy
    rw [Prism.Shape.height_turn,neg_eq_zero] at hy
    exact hf y hy
  have hu := faithful_bound ht hx hi (z:=-z)
    (by rw [Mirror.vertical]; exact hz) hf' h f
  have hb := both_rows ht hx h.le f
  rw [Mirror.matched hp hx] at hu hb
  rw [abs_of_pos h]
  exact ⟨hb.ge.trans hu,hu⟩

end RankBand

end PMix.Fixed
