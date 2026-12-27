module

public import Szemeredi.MomentsTraceLaw
public import Szemeredi.GraphRestrict

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
namespace Szemeredi.Moments.Trace
open Szemeredi.Graph (Generator Joining)


open Szemeredi.Graph (Motion FaceAction Cell boxes box)
open TopologicalSpace

/-! ## The origin output is independent of all auxiliaries given the origin input

At every finite time a projected output test is a function of the origin
input alone. Weak convergence against the entire old grid is enough to
pass the conditional expectation identity to its graph law. -/

variable {Ω X S : Type*} {L : MeasurableSpace Ω} [mo : MeasurableSpace Ω]
  [mx : MeasurableSpace X] {μ : Measure Ω} {ρ : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
  {W V : Ω → X} {q : Ultrafilter S}

theorem auxiliary_of_limits (hL : L ≤ mo) (hw : Measurable W) (hv : MeasurePreserving V μ ρ)
    (hin : mx.comap W ≤ L) {C : Set (Set X)} (hc : Generator C)
    (g : S → X → X) (hg : ∀ s, Measurable (g s))
    (h : ∀ T ∈ C, ∀ A : Set Ω, MeasurableSet[L] A →
      Tendsto (fun s => μ.real (A ∩ W ⁻¹' (g s ⁻¹' T))) q (𝓝 (μ.real (A ∩ V ⁻¹' T)))) :
    Auxiliary hL hw hv := by
  have he : (Q hL).comp (pull hv).toContinuousLinearMap =
      (Q hw.comap_le).comp (pull hv).toContinuousLinearMap := by
    apply hc.ext (μ := (⟨ρ, inferInstance⟩ : ProbabilityMeasure X))
    intro T ht
    have hm (s : S) : MeasurableSet[mx.comap W] (W ⁻¹' (g s ⁻¹' T)) :=
      ⟨_, (hc.meas ht).preimage (hg s), rfl⟩
    let u (s : S) := ind μ (hw.comap_le _ (hm s)) 1
    let v := pull hv (ind ρ (hc.meas ht) 1)
    have lim {a : H μ} (ha : AEStronglyMeasurable[L] a μ) :
        Tendsto (fun s => ⟪a, u s⟫) q (𝓝 ⟪a, v⟫) := by
      refine subspace_weak (q := q) (u := u) (v := v) hL zero_lt_one
        (fun _ => Szemeredi.Graph.mark_norm (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) _)
        ?_ ?_ ha
      · dsimp only [v]
        rw [LinearIsometry.norm_map]
        exact Szemeredi.Graph.mark_norm (⟨ρ, inferInstance⟩ : ProbabilityMeasure X) _
      intro A ha
      simp only [u, v, pull_ind, ind_pair]
      exact h _ ht _ ha
    change Q hL v = Q hw.comap_le v
    apply ext_inner_left ℝ
    intro a
    rw [← innerQ, ← innerQ]
    apply tendsto_nhds_unique (lim (Q_base hL a))
    refine (lim ((Q_base hw.comap_le a).mono hin)).congr' ?_
    exact Eventually.of_forall fun s =>
      (innerQ_of_base hw.comap_le a (ind_base _ (hm s) 1)).trans
        (innerQ_of_base hL a (ind_base _ (hin _ (hm s)) 1)).symm
  exact fun e => DFunLike.congr_fun he e

variable {Y : Type*} [my : MeasurableSpace Y] [Semigroup S]
  [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y]
  [SecondCountableTopology Y] [CompactSpace Y]
  {D : Motion S Y} {E : Motion S X} {ν : ProbabilityMeasure Y}
  {z : Ω → Y × Y} {f : Y → X}

theorem auxiliary_motion
    (hd : D.Proper ν) (hz : MeasurePreserving z μ
      (Szemeredi.Graph.limit q (D.graph ν) : Measure (Y × Y)))
    (hf : Measurable f)
    (hc : ∀ s y, f (D.act s y) = E.act s (f y))
    (hp : ∀ T ∈ E.family, f ⁻¹' T ∈ D.family)
    (hv : MeasurePreserving (fun t => f (z t).2) μ ρ) :
    Auxiliary (measurable_fst.comp hz.measurable).comap_le
      (hf.comp (measurable_fst.comp hz.measurable)) hv := by
  have hi := (Szemeredi.Graph.limit_fixed q continuous_fst (D.input ν)).comp hz
  refine auxiliary_of_limits (q := q) _ _ _ (comap_le_comap_of_eq_comp _ hf rfl)
    E.gen E.act E.meas ?_
  rintro T ht _ ⟨A, ha, rfl⟩
  let F : Set (Y × Y) := Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' (f ⁻¹' T)
  have ht' : Szemeredi.Graph.Test (D.graph ν) F :=
    (Szemeredi.Graph.Test.marginal continuous_fst (D.input ν) ha).inter (hd _ (hp T ht))
  have hlim := ht'.tendsto (Szemeredi.Graph.limit_tendsto q (D.graph ν))
  change Tendsto _ _ (𝓝 (μ.real (z ⁻¹' F)))
  rw [hz.measureReal_preimage ht'.measurable.nullMeasurableSet]
  apply hlim.congr'
  refine Eventually.of_forall fun s => ?_
  let G := (fun y => (y, D.act s y)) ⁻¹' F
  have hg : MeasurableSet G := ht'.measurable.preimage (D.mp ν s).measurable
  have he : (Prod.fst ∘ z) ⁻¹' G = (Prod.fst ∘ z) ⁻¹' A ∩
      (f ∘ Prod.fst ∘ z) ⁻¹' (E.act s ⁻¹' T) := by
    ext y
    simp only [G, F, mem_preimage, mem_inter_iff, Function.comp_apply, hc]
  dsimp only
  rw [← he, hi.measureReal_preimage hg.nullMeasurableSet]
  exact ((D.mp ν s).measureReal_preimage ht'.measurable.nullMeasurableSet).symm

variable {J K : Type*} [Fintype J] [Fintype K]

omit [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y]
  [SecondCountableTopology Y] [CompactSpace Y] [Fintype K] in
theorem box_restrict (p : J → K) {T : Set (Cell J Y)} (ht : T ∈ boxes J Y) :
    (fun y : Cell K Y => y ∘ p) ⁻¹' T ∈ boxes K Y := by
  obtain ⟨A, ha, rfl⟩ := ht
  refine ⟨fun k => {y | ∀ i, p i = k → y ∈ A i}, ?_, ?_⟩
  · intro k
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ha i
  · ext y
    exact ⟨fun h i => h _ i rfl, fun h k i e => e ▸ h i⟩

variable {F : FaceAction S K Y} {R : FaceAction S J Y}
  {η : ProbabilityMeasure (Cell K Y)} {τ ρ₀ : ProbabilityMeasure (Cell J Y)}
  {r : Ω → Grid.Pair K Y}

theorem auxiliary_grid (hd : F.consistent η)
    (hz : MeasurePreserving r μ
      (Szemeredi.Graph.limit q (F.motion.graph η) : Measure (Grid.Pair K Y)))
    (p : J → K)
    (hm : MeasurePreserving (fun y => y ∘ p) (η : Measure (Cell K Y)) (τ : Measure (Cell J Y)))
    (hc : ∀ s i, F.act s (p i) = R.act s i)
    (hr : R.consistent τ) (hs : R.motion.Sends τ ρ₀ q) :
    Auxiliary (Grid.inputs_le hz.measurable)
      (Measurable.of_eval (fun i => (measurable_pi_apply (p i)).comp
        (measurable_fst.comp hz.measurable)))
      (((R.proper hr).output hs).comp
        ((FaceAction.project (D := F) (E := R) q p hm hc).comp hz)) := by
  refine auxiliary_motion (F.proper hd) hz hm.measurable (E := R.motion)
    (fun s y => funext fun i => congrFun (hc s i) (y (p i)))
    (fun _ ht => box_restrict p ht) _

end Szemeredi.Moments.Trace
