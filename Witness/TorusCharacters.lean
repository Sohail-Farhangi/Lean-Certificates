module
public import Witness.Quotient
/-! The two coordinate characters generate the full Borel structure. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

open MeasurableSpace
def phase : C(C1,ℂ) := fourier 1

theorem phase_inj : Function.Injective phase := by
  intro x y h
  simp only [phase,fourier_one] at h
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

theorem phase_norm (x) : ‖phase x‖ = 1 := by
  rw [phase,fourier_one,Circle.norm_coe]

theorem phase_add (x y) : phase (x+y) = phase x * phase y := by
  simp only [phase,fourier_one,AddCircle.toCircle_add]
  rfl

theorem coord_gen (a b : C1) (π : Square → C1) (hm : Measurable π)
    (z : C1) (h : ∀ x, π ((bottom a b).act step x) = z + π x) :
    MeasurableSpace.comap π (inferInstance : MeasurableSpace C1) ≤
      generateFrom (characterSets (bottom a b)) := by
  rw [comap_eq_generateFrom]
  apply generateFrom_le
  rintro _ ⟨A,hA,rfl⟩
  refine measurableSet_generateFrom ⟨phase ∘ π,phase z,phase.continuous.measurable.comp hm,
    fun x => phase_norm _,phase_norm _,.of_forall (fun x => ?_),phase '' A,
    (phase.continuous.measurableEmbedding phase_inj).measurableSet_image' hA,?_⟩
  · simp only [Function.comp_apply,h,phase_add]
  · rw [preimage_comp,preimage_image_eq _ phase_inj]

theorem bottom_discrete (a b : C1) : DiscreteSpectrum (bottom a b) := by
  apply le_antisymm _ (characterSets_le _)
  exact sup_le (coord_gen a b Prod.fst measurable_fst a (fun x => by rw [bottom,rotate]; rfl))
    (coord_gen a b Prod.snd measurable_snd ((2:ℕ) • b) (fun x => by rw [bottom,rotate]; rfl))
end Witness.Torus
