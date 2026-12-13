module
public import Szemeredi.ArrayMove

/-! # A simultaneous local rule on reference and witness inputs -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Keys)
open Graph.Lift

variable {d : ℕ} {X M Z : Type} [MeasurableSpace X] [MeasurableSpace M]
  [MeasurableSpace Z]
  {ρ : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)
  {o v : M → X} {ℓ : Cell (Face d) X → Z}
  {π : Measure (Full d M)} [IsProbabilityMeasure π]
  {ξ η : ProbabilityMeasure (Cell (Face d) M)}
  {W : Trial d M → Full d X}

abbrev total (d : ℕ) := (noise (Node d)).prod (draws (Face d))


theorem noise_repeat {P : Pack d M → Full d X}
    (hp : LocalGrid zeroSupport P) : LocalGrid zeroSupport (repeatDraw (U := Residual d) P) := by
  intro j
  let _ := field M (Iic (zeroSupport j))
  exact measurable_repeat (hp j)

structure Solution (ξ : ProbabilityMeasure (Cell (Face d) M)) (ℓ : Cell (Face d) X → Z)
    (o v : M → X) (W : Trial d M → Full d X) : Prop where
  fresh_law : marked (ξ : Measure _) (total d) W =
    marked (ξ : Measure _) (noise _) (fresh K (each v))
  agreements : ∀ s : Fin d → ℕ, s ≠ 0 →
    ∀ᵐ z ∂trialLaw d (ξ : Measure _), ℓ (W z ∘ cell s) =
      ℓ (fresh K (each o) (onTrial z) ∘ cell s)

omit [MeasurableSpace Z] in
theorem Solution.at_origin [StandardBorelSpace X] (hv : Measurable v)
    (hu : uses W) (h : Solution K ξ ℓ o v W) :
    ∀ᵐ z ∂trialLaw d (ξ : Measure _), W z ∘ cell 0 = each v z.1 := by
  let E := {w : Cell (Face d) M × Full d X | w.2 ∘ cell 0 = each v w.1}
  have he : MeasurableSet E := measurableSet_eq_fun
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)
    ((each_meas hv).comp measurable_fst)
  have hh : ∀ᵐ w ∂marked (ξ : Measure _) (total d) W, w ∈ E := by
    rw [h.fresh_law]
    exact (ae_map_iff (measurable_fst.prodMk (fresh_meas K (each_meas hv))).aemeasurable he).mpr
      (Eventually.of_forall fun z => refresh_origin K (each v z.1,z.2))
  exact (ae_map_iff (measurable_fst.prodMk hu.grid.meas).aemeasurable he).mp hh

attribute [local instance] countable_grid

theorem Solution.transfer [StandardBorelSpace M] [Nonempty X] [MeasurableEq Z]
    (ho : Measurable o) (hv : Measurable v) (hℓ : Measurable ℓ)
    (h : Hierarchy ξ η) (hu : uses W) (hr : Solution K ξ ℓ o v W) : Solution K η ℓ o v W := by
  constructor
  · have hx := fresh_local K hv
    have he := move_law h hu.grid (noise_repeat hx)
      (hr.fresh_law.trans (marked_repeat hx.meas).symm)
    exact he.trans (marked_repeat hx.meas)
  exact fun s hs => move_label h hu.grid (noise_repeat (fresh_local K ho)) hℓ hs
    (hr.agreements s hs)

theorem local_realization [StandardBorelSpace M] [CountablyGenerated M] [Nonempty M]
    [StandardBorelSpace X] [CountablyGenerated X] [Nonempty X] [StandardBorelSpace Z]
    (ho : Measurable o) (hv : Measurable v) (hℓ : Measurable ℓ)
    (hp : MeasurePreserving (fun x => x ∘ cell 0) π (ξ : Measure _))
    (h : Hierarchy ξ η) (hb : Base π) (hs : Symmetric π)
    (he : marked π (noise _) (labelsOf K ℓ o) = marked π (noise _) (labelsOf K ℓ v)) :
    ∃ W : Trial d M → Full d X, uses W ∧ Solution K ξ ℓ o v W ∧ Solution K η ℓ o v W ∧
      ∀ s : Fin d → ℕ, ∀ᵐ z ∂trialLaw d (ξ : Measure _),
        ℓ (W z ∘ cell s) = ℓ (fresh K (each o) (onTrial z) ∘ cell s) := by
  obtain ⟨μ,hc⟩ := couple K hℓ ho hv he
  have hy : Measurable (outcome K v) :=
    (augment_meas K (each_meas hv)).comp (measurable_fst.prodMap measurable_id)
  obtain ⟨W,hu,hr⟩ := produce (Classical.arbitrary M) hb hc.first hp (coupled_symmetry K hs hc) hy
  have hL := recasts_label K hp hc ho hv hℓ hr
  have hR : Solution K ξ ℓ o v W := ⟨recasts_fresh K hp hc hv hr,fun s _ => hL s⟩
  exact ⟨W,hu,hR,hR.transfer K ho hv hℓ h hu,hL⟩

end Szemeredi.Seeds.Grid
