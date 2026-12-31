module

public import PCoeff.LineageCouple
public import PMix.DepthDistance
public import PMix.DepthLaws
public import PMix.DepthRecover
public import PMix.DepthProduct

/-! # Recovering null sets of the past from off-diagonal product laws -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
    (domain_meas U.ch.row (z.state i).val.1.1 (z.state i).val.1.2)
  rw [law,joint,Measure.map_map (z.mseenGap A i) (A.joint_mp (z.state i) (z.frameAt i).2).measurable]
  apply Measure.map_congr
  filter_upwards [(hb.fst.comp hp).quasiMeasurePreserving.ae ha,
    (hb.snd.comp hp).quasiMeasurePreserving.ae ha] with p hq hr
  exact Prod.ext rfl (congrArg₂ dist (A.on_read (v := z.state i) hq)
    (A.on_read (v := z.state i) hr))

end Depth
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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

theorem Centered.laws_eq (h : z.Centered A t ρ) (i : ℕ) :
    h.coupling.laws i = (z.frameAt i).2.map distances := by
  have hf : MeasurePreserving (z.memory A) (z.law A 0) h.coupling.θ :=
    ⟨z.mmemory A,rfl⟩
  have hh : MeasurePreserving (z.seenGap A i) (z.law A i) ((z.frameAt i).2.map distances) :=
    ⟨z.mseenGap A i,z.distance_record A i⟩
  refine PMix.Reversal.past_law_via _ _ _ hf (z.lower_law A i) hh ?_
  filter_upwards [h.ae_graph] with p hp
  exact Prod.ext rfl (congrArg (fun y ↦ dist (z.locate A i p.1.1) (z.locate A i y)) hp.symm)

end Depth
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

theorem past_single {L : ℕ → ProbabilityMeasure PastState} {P : ProbabilityMeasure PastState}
    {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) (h : Tendsto (L ∘ a) atTop (𝓝 P)) :
    PastLimit L P := by
  refine ⟨fun i ↦ {a i},fun i ↦ Finset.singleton_nonempty _,?_,?_⟩
  · intro N
    filter_upwards [ha.eventually (eventually_ge_atTop N)] with i hi
    simpa using hi
  refine h.congr (fun i ↦ ProbabilityMeasure.toMeasure_injective ?_)
  simp [lawMean]

def OffNull (J : ProbabilityMeasure Picture) : Prop :=
  ∀ Z : Set Plane, MeasurableSet Z → (μ.prod μ) Z = 0 →
    (J : Measure Picture) {p | p.2 ∈ Z ∧ p.1.1 ≠ p.1.2} = 0

variable {A z} {ρ : CouplingSpace} {t : ℝ}

theorem Centered.past_law (h : z.Centered A t ρ) {w : U.Tape} (hw : w ∈ shadow z.val) :
    PastLimit h.coupling.laws ((w 0).2.map distances) := by
  obtain ⟨a,ha,ht⟩ := (show MapClusterPt w atTop (past z.val) from hw).tendsto_subseq
  have hs : Tendsto (fun j ↦ (z.frameAt (a j)).2) atTop (𝓝 (w 0).2) := by
    simpa only [past,move,frameAt,Function.comp_apply,zero_add] using
      (tendsto_pi_nhds.mp ht 0).snd_nhds
  apply past_single ha.tendsto_atTop
  simp only [Function.comp_def,h.laws_eq]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hs cont_distances

theorem Centered.recovers (h : z.Centered A t ρ) {w : U.Tape} (hw : w ∈ shadow z.val)
    (ho : OffNull (w 0).2) : h.coupling.Recovers := by
  refine ⟨_,h.past_law hw,?_⟩
  intro Z hz hn
  change ((w 0).2 : Measure Picture).map distances (Z ×ˢ Ioi 0) = 0
  rw [Measure.map_apply cont_distances.measurable (hz.prod measurableSet_Ioi)]
  apply measure_mono_null _ (ho Z hz hn)
  exact fun _ hp ↦ ⟨hp.1,dist_pos.mp hp.2⟩

end Depth
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

def apart : Set Picture := {p | p.1.1 ≠ p.1.2}

theorem mapart : MeasurableSet apart :=
  (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst)).compl

def OffProduct (J : ProbabilityMeasure Picture) : Prop :=
  ((J : Measure Picture).restrict apart).map Prod.snd = (J : Measure Picture) apart • μ.prod μ

variable {J : ProbabilityMeasure Picture}

theorem OffProduct.off_null (h : OffProduct J) : OffNull J := by
  intro Z hz hn
  have he := congrArg (fun m : Measure Plane ↦ m Z) h
  rw [Measure.map_apply measurable_snd hz,Measure.restrict_apply (hz.preimage measurable_snd),
    Measure.smul_apply,smul_eq_mul,hn,mul_zero] at he
  exact he

theorem OffProduct.le (h : OffProduct J) :
    ENNReal.ofReal ((J : Measure Picture).real apart) • μ.prod μ ≤
      (J.map Prod.snd : Measure Plane) := by
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),← h]
  apply Measure.le_iff.mpr
  intro E he
  change _ ≤ (J : Measure Picture).map Prod.snd E
  rw [Measure.map_apply measurable_snd he,Measure.map_apply measurable_snd he]
  exact Measure.restrict_le_self _

end Depth
end PMix.Lineage.Atlas
end
