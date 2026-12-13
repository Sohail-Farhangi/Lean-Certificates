module
public import Szemeredi.ArrayBundle

/-! # Posterior key law on the countable grid -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field cylinders cylinders_gen)
open Graph.Hierarchy (Aux Keys uniform World extended)

variable {d : ℕ} {X L : Type} [MeasurableSpace X] [m : MeasurableSpace L]
  {ρ ω : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)
  {a : L → Cell (Face d) X} {ξ : Measure L} [IsProbabilityMeasure ξ]

theorem noise_cylinder (s : Finset (Node d)) (D : Node d → Set unitInterval)
    (hd : ∀ i ∈ s, MeasurableSet (D i)) :
    noise (Node d) (⋂ i ∈ s, (fun z => z i) ⁻¹' D i) = ∏ i ∈ s, volume (D i) := by
  have h := (iIndep_iff _ _).mp (independent_fields (Node d)) s
    (f := fun i => (fun z : Noise d => z i) ⁻¹' D i) (fun i hi =>
      measurableSet_comap.mpr ⟨D i,hd i hi,rfl⟩)
  exact h.trans (Finset.prod_congr rfl fun i hi => (measurePreserving_eval_infinitePi
    (fun _ : Node d => (volume : Measure unitInterval)) i).measure_preimage (hd i hi).nullMeasurableSet)

def refreshKeys (a : L → Cell (Face d) X) (z : Post d L) := (z.1.1,updated K a z)

theorem refreshKeys_mp [MeasurableEq X] (h : Hierarchy ρ ω)
    (ha : MeasurePreserving a ξ (ω : Measure (Cell (Face d) X))) :
    MeasurePreserving (refreshKeys K a) (postLaw d ξ) (dataLaw d ξ) := by
  have hm : Measurable (refreshKeys K a) :=
    (measurable_fst.comp measurable_fst).prodMk (updated_meas K ha.measurable)
  have hp := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable (μ := postLaw d ξ)).mpr
    (inferInstance : IsProbabilityMeasure (postLaw d ξ))
  refine ⟨hm,?_⟩
  let C := cylinders (Node d) unitInterval
  let H := Set.image2 (· ×ˢ ·) {s : Set L | MeasurableSet s} C
  have hc : Graph.Generator C := cylinders_gen
  have hg : generateFrom H = Prod.instMeasurableSpace :=
    generateFrom_eq_prod generateFrom_measurableSet hc.generate.symm
      isCountablySpanning_measurableSet ⟨fun _ => univ,fun _ => hc.univ_mem,by ext; simp⟩
  refine ext_of_generate_finite H hg.symm (isPiSystem_measurableSet.prod hc.pi) ?_ (by simp)
  rintro _ ⟨B,hb,D,hd,rfl⟩
  rw [Measure.map_apply hm ((show MeasurableSet B from hb).prod (hc.meas hd)),dataLaw,
    Measure.prod_prod,mul_comm]
  obtain ⟨s,A,hA,rfl⟩ := hd
  let U := fun i => if hi : i ∈ s then A ⟨i,hi⟩ else univ
  have hu : ∀ i ∈ s, MeasurableSet (U i) := by
    intro i hi
    simp [U,hi,hA]
  have he : {x : Noise d | ∀ i : s, x i.val ∈ A i} =
      ⋂ i ∈ s, (fun x => x i) ⁻¹' U i := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_preimage]
    constructor
    · intro f i hi
      simpa [U,hi] using f ⟨i,hi⟩
    intro f i
    simpa [U,i.prop] using f i i.prop
  rw [he,noise_cylinder _ _ hu,← updated_cylinder K h ha s U hu hb]
  congr 1
  ext z
  simp [refreshKeys,and_comm]

end Szemeredi.Seeds.Grid
