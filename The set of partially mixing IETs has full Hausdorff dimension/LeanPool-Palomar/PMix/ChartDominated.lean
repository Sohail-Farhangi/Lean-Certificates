module

public import PMix.ChartTarget

/-! # A finite envelope for the convergence of varying events -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem area_limit {Y : Type*} [MeasurableSpace Y] {M : Measure Y}
    {Z S : Set Y} {E : ℕ → Set Y} (hz : MeasurableSet Z) (hf : M Z ≠ ⊤)
    (he : ∀ j, MeasurableSet (E j)) (hs : MeasurableSet S)
    (hb : ∀ j, E j ⊆ Z) (hc : ∀ᵐ a ∂M, ∀ᶠ j in atTop, a ∈ E j ↔ a ∈ S) :
    Tendsto (fun j ↦ M.real (E j)) atTop (𝓝 (M.real S)) := by
  have hi : Integrable (Z.indicator (fun _ ↦ (1 : ℝ))) M :=
    (integrable_indicator_iff hz).mpr (integrableOn_const hf)
  have hm (j : ℕ) : Measurable ((E j).indicator fun _ ↦ (1:ℝ)) := measurable_const.indicator (he j)
  have hl := tendsto_integral_of_dominated_convergence
    (F := fun j ↦ (E j).indicator (fun _ ↦ (1 : ℝ))) (f := S.indicator (fun _ ↦ (1 : ℝ)))
    _ (fun j ↦ (hm j).aestronglyMeasurable) hi
  have hn (j : ℕ) : ∀ᵐ a ∂M, ‖(E j).indicator (fun _ ↦ (1:ℝ)) a‖ ≤
      Z.indicator (fun _ ↦ (1:ℝ)) a := by
    refine .of_forall fun a ↦ ?_
    by_cases ha : a ∈ E j
    · simp [ha,hb j ha]
    by_cases hu : a ∈ Z <;> simp [ha,hu]
  have ht : ∀ᵐ a ∂M, Tendsto (fun j ↦ (E j).indicator (fun _ ↦ (1:ℝ)) a) atTop
      (𝓝 (S.indicator (fun _ ↦ (1:ℝ)) a)) := by
    filter_upwards [hc] with a ha
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha] with j hj
    by_cases hh : a ∈ S
    · rw [indicator_of_mem hh,indicator_of_mem (hj.mpr hh)]
    rw [indicator_of_notMem hh,indicator_of_notMem (mt hj.mp hh)]
  have hv (s : Set Y) (h : MeasurableSet s) :
      (∫ a, s.indicator (fun _ ↦ (1:ℝ)) a ∂M) = M.real s := integral_indicator_one h
  simpa only [hv S hs,fun j ↦ hv _ (he j)] using hl hn ht

end PMix.Reversal
