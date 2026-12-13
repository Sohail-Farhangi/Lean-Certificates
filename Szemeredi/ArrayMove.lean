module
public import Szemeredi.ArrayMatched

/-! # Transferring fresh-grid law and local identities to witness input -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Keys)
open Graph.Lift

variable {d : ℕ} {X M T Z : Type} [MeasurableSpace X] [MeasurableSpace M]
  [mT : MeasurableSpace T] [MeasurableSpace Z]
  {ξ η : ProbabilityMeasure (Cell (Face d) M)}
  {ρ : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)
  {τ : Measure T} [IsProbabilityMeasure τ] {o : M → X}
  {P Q : Cell (Face d) M × T → Full d X}

theorem fresh_local (ho : Measurable o) : LocalGrid zeroSupport (fresh K (each o)) := by
  intro u
  let j := zeroSupport u
  have hm := (refresh_local K u)
  have he := each_field ho (Iic j)
  let _ := field X (Iic j)
  let _ := field M (Iic j)
  exact hm.comp (he.prodMap measurable_id)

theorem panel_local (b : X) (hp : LocalGrid zeroSupport P) : LocalGrid id (panel b ∘ P) := by
  intro j
  let _ := field M (Iic j)
  apply Measurable.of_eval
  intro u
  by_cases h : u ∈ segment j
  · simp only [Function.comp_apply,panel,pad,ite_eq_left h,id_eq]
    exact (hp u).mono (sup_le_sup_right (MeasurableSpace.comap_mono
      (show field M (Iic (zeroSupport u)) ≤ field M (Iic j) from iSup_le fun i =>
        iSup_le fun hi => le_localField (coordinate M) (show i ∈ Iic j from
          le_trans (show i ≤ zeroSupport u from hi) (show zeroSupport u ≤ j from h)))) _) le_rfl
  simp only [Function.comp_apply,panel,pad,ite_eq_right h]
  exact measurable_const

theorem marked_post {L : Type} [MeasurableSpace L] {g : X → Z} {f : L × T → X}
    (μ : Measure L) (τ : Measure T) (hf : Measurable f) (hg : Measurable g) :
    (marked μ τ f).map (Prod.map id g) = marked μ τ (g ∘ f) := by
  unfold marked
  rw [Measure.map_map (measurable_id.prodMap hg) (measurable_fst.prodMk hf)]
  rfl

theorem move_law [Nonempty X] [StandardBorelSpace M] [CountablyGenerated T]
    (h : Hierarchy ξ η) (hp : LocalGrid zeroSupport P) (hq : LocalGrid zeroSupport Q)
    (he : marked (ξ : Measure _) τ P = marked (ξ : Measure _) τ Q) :
    marked (η : Measure _) τ P = marked (η : Measure _) τ Q := by
  let b := Classical.arbitrary X
  have he' : marked (ξ : Measure _) τ (panel b ∘ P) = marked (ξ : Measure _) τ (panel b ∘ Q) := by
    rw [← marked_post _ _ hp.meas (panel_meas b),← marked_post _ _ hq.meas (panel_meas b),he]
  have ht := h.transfer_lift (panel_local b hp) (panel_local b hq) he'
  have hr := congrArg (fun ν => Measure.map (Prod.map id (flatten (d := d) (X := X))) ν) ht
  rw [marked_post _ _ (panel_local b hp).meas flatten_meas,
    marked_post _ _ (panel_local b hq).meas flatten_meas] at hr
  simpa only [Function.comp_def,flatten_panel] using hr

theorem field_cell {s : Fin d → ℕ} {i : Fin d} (hs : s i ≠ 0) (j : Face d) :
    zeroSupport (cell s j) ≤ Graph.opposite i := by
  intro k hk
  refine Finset.mem_erase.mpr ⟨fun he => ?_, Finset.mem_univ _⟩
  subst k
  simp only [mem_zeroSupport,cell_val] at hk
  split at hk
  · exact hs (Option.some.inj hk)
  contradiction

theorem local_read {s : Fin d → ℕ} {i : Fin d} (hs : s i ≠ 0) (hp : LocalGrid zeroSupport P) :
    Measurable[(field M (Iic (Graph.opposite i))).prod mT,_] (fun z => P z ∘ cell s) := by
  let _ := field M (Iic (Graph.opposite i))
  apply Measurable.of_eval
  intro j
  exact (hp (cell s j)).mono (sup_le_sup_right (MeasurableSpace.comap_mono
    (iSup_le fun k => iSup_le fun hk => le_localField _ (show k ∈ Iic (Graph.opposite i) from
      le_trans (show k ≤ zeroSupport (cell s j) from hk) (field_cell hs j)))) _) le_rfl

theorem move_label [MeasurableEq Z] (h : Hierarchy ξ η)
    (hp : LocalGrid zeroSupport P) (hq : LocalGrid zeroSupport Q)
    {ℓ : Cell (Face d) X → Z} (hℓ : Measurable ℓ) {s : Fin d → ℕ} (hs : s ≠ 0)
    (he : ∀ᵐ z ∂((ξ : Measure _).prod τ), ℓ (P z ∘ cell s) = ℓ (Q z ∘ cell s)) :
    ∀ᵐ z ∂((η : Measure _).prod τ), ℓ (P z ∘ cell s) = ℓ (Q z ∘ cell s) := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext hs)
  let E := {z | ℓ (P z ∘ cell s) ≠ ℓ (Q z ∘ cell s)}
  have ha : MeasurableSet[(field M (Iic (Graph.opposite i))).prod mT] E :=
    (measurableSet_eq_fun (hℓ.comp (local_read hi hp)) (hℓ.comp (local_read hi hq))).compl
  have hm : MeasurableSet E :=
    sup_le ((MeasurableSpace.comap_mono (Graph.Hierarchy.field_le _ _)).trans measurable_fst.comap_le)
      measurable_snd.comap_le _ ha
  rw [ae_iff] at he ⊢
  refine Eq.trans ?_ he
  rw [Measure.prod_apply_symm hm,Measure.prod_apply_symm hm]
  refine lintegral_congr_ae (Eventually.of_forall fun v => h.agree_lower (Graph.opposite i) _ ?_)
  have ht : Measurable[field M (Iic (Graph.opposite i)),(field M (Iic (Graph.opposite i))).prod mT]
      (fun x : Cell (Face d) M => (x,v)) := measurable_id.prodMk measurable_const
  exact ht ha

end Szemeredi.Seeds.Grid
