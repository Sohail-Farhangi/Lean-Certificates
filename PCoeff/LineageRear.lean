module

public import PCoeff.LineageNormalized
public import PCoeff.LineageShadow

/-! # At every accumulation point the past recovers the actual height -/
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


set_option maxHeartbeats 600000 in
theorem chart_rear (reg : Fit D δ U.initialHeight ω) (u : U.states ω) :
    u.val.1.2 = U.shadow u.val := by
  have sy (b : ℕ) : U.shadow (U.cell ω (b+1)) = ray (U.mat (ω b)) (U.shadow (U.cell ω b)) := by
    have e := U.shadow_pass (U.cell_link ω reg b) (by simp [cell])
    exact e
  have ht := U.dual_limit reg (U.rAt ω) (fun b ↦ U.shadow (U.cell ω b))
    (fun b ↦ ⟨fun i ↦ ((U.r_position reg b).1 i).le,(U.r_position reg b).2⟩)
    (fun _ ↦ U.shadow_simple _) (U.r_position reg 0).1 (U.shadow_pos _)
    (U.r_pass reg) sy
  obtain ⟨b,hb,hs⟩ := (show MapClusterPt u.val atTop (U.cell ω) from u.property).tendsto_subseq
  have hf := hs.fst_nhds.snd_nhds.dist (U.shadow_cont.continuousAt.tendsto.comp hs)
  exact dist_eq_zero.mp (tendsto_nhds_unique hf (ht.comp hb.tendsto_atTop))

end Atlas

end PMix.Lineage
