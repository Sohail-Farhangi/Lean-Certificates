module

public import Szemeredi.MomentsFinite

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction coordinate field Hierarchy Motion)
open Szemeredi.Seeds (RelativeTo localField le_localField)


/-! ## Conditional expectation from a fresh extension -/

variable {Ω T : Type} {m : MeasurableSpace Ω}
  [mo : MeasurableSpace Ω] [MeasurableSpace T]
  {μ : Measure Ω} {τ : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure τ]
  {a : Ω → Ω} {g : Ω × T → Ω}

omit [IsProbabilityMeasure μ] in
theorem base_preserving (hg : MeasurePreserving g (μ.prod τ) μ)
    (ha : Measurable a) (he : ∀ z, a (g z) = z.1) :
    MeasurePreserving a μ μ := by
  refine ⟨ha,?_⟩
  calc
    _ = (μ.prod τ).map (a ∘ g) := (congrArg (Measure.map a) hg.map_eq.symm).trans
      (Measure.map_map ha hg.measurable)
    _ = _ := by rw [show a ∘ g = Prod.fst from funext he]; exact measurePreserving_fst.map_eq

theorem conditional_extension (hg : MeasurePreserving g (μ.prod τ) μ)
    (ha : Measurable a) (he : ∀ z, a (g z) = z.1)
    {P F : Ω → ℝ} (hp : Measurable P) (hi : Integrable P μ)
    (hm : m ≤ mo.comap a) (hf : Measurable[m] (F ∘ a))
    (he' : ∀ x, F x = ∫ t, P (g (x,t)) ∂τ) :
    μ[P | m] =ᵐ[μ] F ∘ a := by
  have hr := base_preserving hg ha he
  have hi' : Integrable (fun y => P (g y)) (μ.prod τ) := hg.integrable_comp_of_integrable hi
  have hF : Measurable F := by
    rw [show F = _ from funext he']
    exact (hp.comp hg.measurable).stronglyMeasurable.integral_prod_right'.measurable
  have hFi : Integrable F μ := by
    rw [show F = _ from funext he']
    exact hi'.integral_prod_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq (hm.trans ha.comap_le) hi
    (fun _ _ _ => (hr.integrable_comp_of_integrable hFi).integrableOn)
    ?_ hf.stronglyMeasurable.aestronglyMeasurable).symm
  intro C hc _
  obtain ⟨B,hb,rfl⟩ := measurableSet_comap.mp (hm C hc)
  rw [show (∫ x in a ⁻¹' B, (F ∘ a) x ∂μ) = ∫ x in B, F x ∂μ from
    Szemeredi.Graph.integral_pull hr hF hb,
    ← Szemeredi.Graph.integral_pull hg hp (ha hb)]
  have hpre : g ⁻¹' (a ⁻¹' B) = B ×ˢ univ := by
    ext z
    simp only [mem_preimage,he,mem_prod,mem_univ,and_true]
  rw [hpre, setIntegral_prod _ hi'.integrableOn]
  simp only [setIntegral_univ,he']

end Szemeredi.Moments.Grid
