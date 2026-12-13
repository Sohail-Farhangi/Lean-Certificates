module
public import Szemeredi.ArrayRealization

/-! # Deterministic hierarchical sampling from a vector of uniforms -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory

namespace Szemeredi.Graph.Hierarchy

open Seeds

variable {J Y : Type} [PartialOrder J] [Fintype J] [MeasurableSpace Y]
  {ρ ω : ProbabilityMeasure (Cell J Y)} (K : Keys ρ)

abbrev wfOrder (J : Type) [PartialOrder J] [Fintype J] : WellFounded ((· < ·) : J → J → Prop) :=
  Finite.wellFounded_of_trans_of_irrefl _

def Keys.replay (u : Aux J) : Cell J Y :=
  (wfOrder J).fix (C := fun _ => Y) fun j f => K.draw j ((fun i => f i.val i.prop),u j)

theorem Keys.replay_apply (u : Aux J) (j : J) :
    K.replay u j = K.draw j (below j (K.replay u),u j) := by
  unfold replay
  rw [WellFounded.fix_eq]
  rfl

theorem Keys.replay_agree (u v : Aux J) (j : J) (h : ∀ i ≤ j, u i = v i) :
    K.replay u j = K.replay v j := by
  induction j using (wfOrder J).induction with
  | h j ih =>
    rw [K.replay_apply u j,K.replay_apply v j,h j le_rfl]
    exact congrArg (fun p => K.draw j (p,v j)) (funext fun i =>
      ih i.val i.prop fun r hr => h r (le_trans hr (le_of_lt i.prop)))

theorem Keys.replay_local (j : J) :
    Measurable[field unitInterval (Iic j)] (fun u => K.replay u j) := by
  induction j using (wfOrder J).induction with
  | h j ih =>
    let _ := field unitInterval (Iic j)
    have hu : Measurable (fun u : Aux J => u j) :=
      measurable_iff_comap_le.mpr (le_localField (coordinate unitInterval)
        (show j ∈ Iic j from le_rfl))
    have hp : Measurable (fun u => below j (K.replay u)) := by
      apply Measurable.of_eval
      intro i
      exact (ih i.val i.prop).mono (iSup_le fun r => iSup_le fun hr =>
        le_localField _ (show r ∈ Iic j from le_trans hr (le_of_lt i.prop))) le_rfl
    have he : (fun u => K.replay u j) = fun u => K.draw j (below j (K.replay u),u j) :=
      funext fun u => K.replay_apply u j
    rw [he]
    exact (K.md j).comp (hp.prodMk hu)

theorem Keys.replay_meas : Measurable K.replay :=
  Measurable.of_eval fun j => (K.replay_local j).mono (field_le _ _) le_rfl

def Keys.bundle (z : World J Y) : Aux J := fun j => K.key j z

omit [Fintype J] in
theorem Keys.bundle_meas : Measurable K.bundle := Measurable.of_eval K.meas

theorem Keys.bundle_mp (h : Hierarchy ρ ω) : MeasurePreserving K.bundle (extended ρ) (uniform J) := by
  have hi : iIndepFun K.key (extended ρ) := K.independent h
  refine ⟨K.bundle_meas,(hi.map_fun_eq_pi_map (fun i => (K.meas i).aemeasurable)).trans ?_⟩
  exact congrArg Measure.pi (funext fun j => (show MeasurePreserving (K.key j)
    (extended ρ) volume from measurePreserving_snd.comp (K.pair j)).map_eq)

theorem Keys.replay_bundle {ν : Measure (World J Y)}
    (h : ∀ j, ∀ᵐ z ∂ν, K.draw j (below j z.1,K.key j z) = z.1 j) :
    K.replay ∘ K.bundle =ᵐ[ν] Prod.fst := by
  filter_upwards [ae_all_iff.mpr h] with z hz
  funext j
  induction j using (wfOrder J).induction with
  | h j ih =>
    change K.replay (K.bundle z) j = z.1 j
    rw [K.replay_apply,← hz j]
    exact congrArg (fun p => K.draw j (p,K.key j z)) (funext fun i => ih i.val i.prop)

theorem Keys.replay_law (h : Hierarchy ρ ω) :
    MeasurePreserving K.replay (uniform J) (ρ : Measure (Cell J Y)) := by
  refine ⟨K.replay_meas,?_⟩
  rw [← (K.bundle_mp h).map_eq,Measure.map_map K.replay_meas K.bundle_meas,
    Measure.map_congr (K.replay_bundle K.recovers)]
  exact measurePreserving_fst.map_eq

end Szemeredi.Graph.Hierarchy
