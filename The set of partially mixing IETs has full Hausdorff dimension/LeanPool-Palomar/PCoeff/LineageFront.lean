module

public import PCoeff.LineageLetters

/-! # Recovering the rescaled width at every limiting record -/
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


theorem chart_front (reg : Fit D δ U.initialHeight ω) (u : U.states ω) :
    ∃ s : ℝ, 1 ≤ s ∧ u.val.1.1 = s • (U.chart u.val).w := by
  obtain ⟨b,_,hb⟩ := (show MapClusterPt u.val atTop (U.cell ω) from u.property).tendsto_subseq
  obtain ⟨s,hs,c,hc,ht⟩ := isCompact_Icc.tendsto_subseq
    (x := U.sizeAt ω ∘ b) (fun j ↦ U.size_mem ω reg _)
  have hw := U.cont_w.continuousAt.tendsto.comp hb
  refine ⟨s,hs.1,tendsto_nhds_unique (hb.fst_nhds.fst_nhds.comp hc.tendsto_atTop)
    ((ht.smul (hw.comp hc.tendsto_atTop)).congr fun j ↦ ?_)⟩
  change U.sizeAt ω (b (c j)) • (U.chart (U.cell ω (b (c j)))).w = U.wAt ω (b (c j))
  rw [U.chart_width,U.width_tail]

end Atlas

end PMix.Lineage
