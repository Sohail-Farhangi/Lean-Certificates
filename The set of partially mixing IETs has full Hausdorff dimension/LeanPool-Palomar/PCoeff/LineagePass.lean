module

public import PCoeff.LineageChart
public import PCoeff.TapeMove

/-! # Transport of the signed coordinate across one whole bundle -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
variable (U : Atlas n)

open PMix.Fixed PMix.Fixed.Tape PMix.Fixed.Beds
variable {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}


variable {u v : U.Cell}

theorem chart_shift (h : U.Link u v) (h₀ : u.2.2.1 = u.2.2.2 0) :
    U.history v = fun j ↦ U.history u ((U.label u.2.2.1).len+j) := by
  have he : U.bundles v = fun l ↦ U.bundles u (1+l) := by
    unfold bundles
    rw [h.2.2]
    rfl
  have hs : seam (U.bundles u) 1 = (U.label u.2.2.1).len := by
    simpa only [zero_add,seam_zero,h₀,bundles,Function.comp_apply] using
      (seam_step (U.bundles u) 0)
  funext j
  rw [history,he,unroll_move,hs]
  rfl

theorem chart_pass (h : U.Link u v) (h₀ : u.2.2.1 = u.2.2.2 0) :
    (U.chart v).z = Suspend.act U.ch.row (U.pulse u.2.2.1) (U.chart u).z := by
  have hh := unroll_block (U.bundles u) 0
  rw [seam_zero] at hh
  change pastAt U.ch.cut U.ch.standard (U.history v) 0 =
    Suspend.act U.ch.row (U.pulse u.2.2.1) (pastAt U.ch.cut U.ch.standard (U.history u) 0)
  rw [U.chart_shift h h₀,past_move,add_zero,h₀]
  have h' := past_word U.ch.cut U.ch.standard (U.history u) 0 (U.bundles u 0).len
  rw [zero_add,history,hh] at h'
  exact h'.symm

end Atlas

end PMix.Lineage
