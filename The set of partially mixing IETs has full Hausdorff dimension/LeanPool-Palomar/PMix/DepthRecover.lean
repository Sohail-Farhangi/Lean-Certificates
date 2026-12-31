module

public import PMix.DepthLaws

/-! # A limiting past picture determines a limit for the singular-mass test -/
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
end PMix.Reversal.Atlas
