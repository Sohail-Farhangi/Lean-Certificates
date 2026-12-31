module

public import PMix.DepthLower
public import PMix.SingularSlice

/-! # Recording the old pair and one geometric distance -/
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

def distances (p : Picture) : PastState := (p.2,dist p.1.1 p.1.2)

theorem cont_distances : Continuous distances :=
  continuous_snd.prodMk (continuous_fst.fst.dist continuous_fst.snd)

def seenGap (i : ℕ) (p : (z.C A i).Pair × Plane) : PastState :=
  (p.2, dist ((z.C A i).read p.1.1) ((z.C A i).read p.1.2))

theorem mseenGap (i : ℕ) : Measurable (z.seenGap A i) :=
  measurable_snd.prodMk ((((z.C A i).read_meas.comp
    (measurable_fst.comp measurable_fst))).dist ((z.C A i).read_meas.comp
      (measurable_snd.comp measurable_fst)))

include A in
theorem both (i : ℕ) : Both (z.state i) ((z.frameAt i).2.map Prod.fst) := by
  obtain ⟨b,k,hb,_,h,_⟩ := realize_adjacent (actual_move z.property (-(i:ℤ)))
  rw [show move (-(i:ℤ)) z.val 0 = z.frameAt i by simp [move,frameAt]] at h
  exact A.both (b := b) (k := k) (u := z.state i)
    h.fst_nhds (A.picture_limit (b := b) (k := k) h.snd_nhds)

theorem distance_record (i : ℕ) :
    (z.law A i).map (z.seenGap A i) = (((z.frameAt i).2 : Measure Picture).map distances) := by
  have hb := z.both A i
  have hp : MeasurePreserving (Prod.fst : Picture → Graph) (z.frameAt i).2
      ((z.frameAt i).2.map Prod.fst) := ⟨measurable_fst,rfl⟩
  have ha := ae_restrict_mem (μ := (volume : Measure Plane))
    (domain_meas (z.state i).val.1.1 (z.state i).val.1.2)
  rw [law,joint,Measure.map_map (z.mseenGap A i) (A.joint_mp (z.state i) (z.frameAt i).2).measurable]
  apply Measure.map_congr
  filter_upwards [(hb.fst.comp hp).quasiMeasurePreserving.ae ha,
    (hb.snd.comp hp).quasiMeasurePreserving.ae ha] with p hq hr
  exact Prod.ext rfl (congrArg₂ dist (A.on_read (v := z.state i) hq)
    (A.on_read (v := z.state i) hr))

end Depth
end PMix.Reversal.Atlas
