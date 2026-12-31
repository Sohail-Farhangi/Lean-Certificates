module

public import PCoeff.LineageDistances
public import PCoeff.LineageEscape
public import PCoeff.LineagePlay
public import PMix.DepthPositive
public import PMix.MarkedView
public import PMix.TheoremViews

/-! # Partial mixing from a uniform alignment bound and spectral views -/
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

def Bounded (a : ℝ) := ∀ (u : U.states ω) (s : ℝ), 0 < s →
    (A.Frame u).area.real (A.aligned u s) ≤ 1 - a

theorem agree_bound {t a : ℝ} (ht : 0 < t) (ha : Bounded A a) :
    (z.C A 0).area.real (z.agree A t) ≤ 1-a := by
  have hσ : IsProbabilityMeasure (z.C A 0).area := A.probability _
  have hd := (ENNReal.tendsto_toReal (measure_ne_top (z.C A 0).area _)).comp
    (tendsto_measure_iUnion_atTop (μ := (z.C A 0).area) (z.agree_mono A t))
  apply le_of_tendsto hd
  refine Eventually.of_forall fun i ↦ ?_
  change (z.C A 0).area.real (z.agreeAt A t i) ≤ _
  rw [agreeAt,(z.lower_mp A i).measureReal_preimage (A.maligned _ _).nullMeasurableSet]
  exact ha _ _ (mul_pos (inv_pos.mpr (z.down A i).pos) ht)

variable {A z} {ρ : CouplingSpace} {t : ℝ}

variable {w : U.Tape}

theorem Centered.old_law (h : z.Centered A t ρ) (hw : w ∈ shadow z.val) :
    (w 0).2.map Prod.snd = ρ := by
  refine (A.old_shadow z.property hw).trans ?_
  simpa only [frameAt,Nat.cast_zero,neg_zero] using h.old

theorem Centered.nontrivial {a : ℝ} (ha : 0 < a) (hb : Bounded A a) (h : z.Centered A t ρ) (hw : w ∈ shadow z.val) :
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
  exact (show 1-a < 1 by linarith).not_ge (hf.trans (z.agree_bound A h.pos hb))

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

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}


structure Admitted.SpectralView (M : ι → ProbabilityMeasure ℝ) (u : U.states ω)
    (J : ProbabilityMeasure Picture) (b k : ℕ → ℕ)
    (π : ι → ProbabilityMeasure (Book (n+2))) : Prop where
  high : Tendsto b atTop atTop
  late : Tendsto k atTop atTop
  state : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)
  law : Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 J)
  phases : ∀ i, Tendsto (marked U ω (M i) ∘ b) atTop (𝓝 (π i))
  alone : ∀ i, (A.Frame u).Alone (A.intrinsic u (J.map Prod.fst)) (π i : Measure (Book (n+2)))

def Admitted.Finish (M : ι → ProbabilityMeasure ℝ) : Prop :=
  ∀ {u : U.states ω} {J : ProbabilityMeasure Picture} {b k : ℕ → ℕ}
    {π : ι → ProbabilityMeasure (Book (n+2))},
    A.SpectralView M u J b k π → Depth.OffProduct J

theorem Admitted.choose_view {z : U.Tape} (hz : z ∈ U.actual ω)
    (hd : ∀ i, Cascade.Diffuse (M i) (U.roofAt ω)) :
    ∃ w ∈ shadow z, ∃ u b k π, A.SpectralView M u (w 0).2 b k π := by
  obtain ⟨v,hv,rfl⟩ := Marked.lift_tape A M hz
  obtain ⟨w,hw,u,hu,h⟩ := Marked.choose_shadow A hv hd
  obtain ⟨b,k,hb,hk,ht,_⟩ := Marked.realize_adjacent (Marked.actual_shadow hv hw)
  refine ⟨Marked.strip w,Marked.strip_shadow hw,u,b,k,(w 0).2,hb,hk,?_,
    ht.fst_nhds.snd_nhds,fun i ↦ tendsto_pi_nhds.mp ht.snd_nhds i,h⟩
  rw [hu]
  exact ht.fst_nhds.fst_nhds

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

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

open Depth

theorem Admitted.pm_of_view {a : ℝ} (ha : 0 < a) (hb : Depth.Bounded A a)
    (hd : ∀ i, Cascade.Diffuse (M i) (U.roofAt ω)) (hr : A.Finish M) :
    PM (exchange U.docket.π (U.docket.strip (U.parameter ω))) a := by
  have hT := exchange_preserves U.docket.π (U.docket.norm (U.normalized ω))
  apply PM.of_graph_domination hT ha.le
  intro ρ hρ
  obtain ⟨z,t,h⟩ := choose_center A hρ
  obtain ⟨w,hw,u,b,k,π,hv⟩ := A.choose_view z.property hd
  have hc := hr hv
  have hdom := hc.le
  rw [h.old_law hw] at hdom
  have hprod := hρ.prod_ergodic hdom (h.nontrivial ha hb hw) hT
  have : IsProbabilityMeasure (z.C A 0).area := A.probability _
  have hs := h.coupling.singular_le (h.recovers hw hc.off_null)
    (z.magree A t) (z.persistent A t)
  have hle : a ≤ 1 - singularMass ρ := by linarith [z.agree_bound A h.pos hb]
  rw [← hρ.decomposition hT hprod]
  apply le_trans _ (le_add_of_nonneg_right (Measure.zero_le _))
  refine Measure.le_iff.mpr fun E _ ↦ ?_
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _

end PMix.Lineage.Atlas
end
