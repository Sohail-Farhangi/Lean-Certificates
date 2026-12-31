module

public import PMix.DepthEscape
public import PMix.DepthProduct
public import PMix.PastDiagonal
public import PMix.ChainGap
public import PMix.TapeOld

/-! # Every past limit sees genuine separation -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

variable {A z} {ρ : CouplingSpace} {t : ℝ}

variable {w : U.Tape}

theorem Centered.old_law (h : z.Centered A t ρ) (hw : w ∈ shadow z.val) :
    (w 0).2.map Prod.snd = ρ := by
  refine (A.old_shadow z.property hw).trans ?_
  simpa only [frameAt,Nat.cast_zero,neg_zero] using h.old

theorem Centered.nontrivial (h : z.Centered A t ρ) (hw : w ∈ shadow z.val) :
    0 < ((w 0).2 : Measure Picture).real apart := by
  have : IsProbabilityMeasure (z.C A 0).area := A.probability _
  by_contra! hn
  have he : ((w 0).2 : Measure Picture) apart = 0 := by
    by_contra he
    exact (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr he
      (le_antisymm hn measureReal_nonneg)
  have hm : ((w 0).2.map distances : Measure PastState) (univ ×ˢ Ioi 0) = 0 := by
    change ((w 0).2 : Measure Picture).map distances _ = _
    rw [Measure.map_apply cont_distances.measurable (MeasurableSet.univ.prod measurableSet_Ioi)]
    exact measure_mono_null (fun _ hp ↦ dist_pos.mp hp.2) he
  have hf := h.coupling.full_of_diagonal (z.magree A t) (z.persistent A t) (h.past_law hw) hm
  obtain ⟨r,hr,hb⟩ := A.chain.attain_gap
  exact hr.not_ge (hf.trans (hb _ (z.agree_attained A h.pos)))

end Depth
end PMix.Reversal.Atlas
