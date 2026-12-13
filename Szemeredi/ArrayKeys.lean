module
public import Szemeredi.ArrayNodeKey
public import Szemeredi.ArrayInnovation
public import Szemeredi.ArraySeeds

/-! # Randomized keys on a finite partially ordered set -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph.Hierarchy

open Seeds ProbabilityTheory

variable {J Y : Type} [PartialOrder J] [MeasurableSpace Y]
  {ρ ω : ProbabilityMeasure (Cell J Y)}

def below (j : J) (z : Cell J Y) : Iio j → Y := fun i => z i.val

theorem below_meas (j : J) : Measurable (below (Y := Y) j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem below_field (j : J) : observed (below (Y := Y) j) = field Y (Iio j) := by
  rw [observed_pi]
  apply le_antisymm
  · exact iSup_le fun i => le_localField (coordinate Y) i.prop
  · exact iSup_le fun i => iSup_le fun hi =>
      le_iSup (fun r : Iio j => coordinate Y r.val) ⟨i,hi⟩

omit [PartialOrder J] in
theorem field_le (Y : Type) [MeasurableSpace Y] (S : Set J) :
    field Y S ≤ (inferInstance : MeasurableSpace (Cell J Y)) :=
  localField_le _ (fun i => (measurable_pi_apply i).comap_le) _

abbrev Aux (J : Type) := J → unitInterval
abbrev uniform (J : Type) [Fintype J] : Measure (Aux J) :=
  Measure.pi fun _ => volume

abbrev World (J Y : Type) := Cell J Y × Aux J

abbrev extended [Fintype J] (ρ : ProbabilityMeasure (Cell J Y)) : Measure (World J Y) :=
  (ρ : Measure (Cell J Y)).prod (uniform J)

structure Keys (ρ : ProbabilityMeasure (Cell J Y)) where
  inverse : J → Y × unitInterval → unitInterval
  draw : ∀ j : J, (Iio j → Y) × unitInterval → Y
  mi : ∀ j, Measurable (inverse j)
  md : ∀ j, Measurable (draw j)
  uniformity : ∀ j, MeasurePreserving (fun z => (below j z.1, inverse j (z.1 j,z.2)))
    ((ρ : Measure (Cell J Y)).prod volume) (((ρ : Measure (Cell J Y)).map (below j)).prod volume)
  reconstruct : ∀ j, ∀ᵐ z ∂((ρ : Measure (Cell J Y)).prod (volume : Measure unitInterval)),
    draw j (below j z.1, inverse j (z.1 j,z.2)) = z.1 j

theorem keys_exist [Fintype J] [StandardBorelSpace Y] (h : Hierarchy ρ ω) :
    Nonempty (Keys ρ) := by
  have hr : ∀ j : J, ∃ r : Y → Iio j → Y, Measurable r ∧
      ∀ᵐ z ∂(ρ : Measure (Cell J Y)), below j z = r (z j) := by
    intro j
    choose f hf he _ using fun i : Iio j => h.restrict j _ (le_of_lt i.prop)
    refine ⟨fun y i => f i y, Measurable.of_eval hf,?_⟩
    filter_upwards [ae_all_iff.mpr he] with z hz
    exact funext hz
  choose r mr er using hr
  obtain ⟨z,_⟩ := nonempty_of_measure_ne_zero (show (ρ : Measure (Cell J Y)) univ ≠ 0 by simp)
  have hn : ∀ j : J, Nonempty Y := fun j => ⟨z j⟩
  choose g f mg mf hu hd using fun j =>
    let _ := hn j
    decoder (μ := (ρ : Measure (Cell J Y))) (below_meas j) (measurable_pi_apply j) (mr j) (er j)
  exact ⟨g,f,mg,mf,hu,hd⟩

variable [Fintype J] (K : Keys ρ)

def Keys.key (j : J) (z : World J Y) : unitInterval := K.inverse j (z.1 j,z.2 j)

omit [Fintype J] in
theorem Keys.meas (j : J) : Measurable (K.key j) :=
  (K.mi j).comp (((measurable_pi_apply j).comp measurable_fst).prodMk
    ((measurable_pi_apply j).comp measurable_snd))

theorem Keys.pair (j : J) :
    MeasurePreserving (fun z => (below j z.1,K.key j z)) (extended ρ)
      (((ρ : Measure (Cell J Y)).map (below j)).prod volume) :=
  (K.uniformity j).comp ((MeasurePreserving.id _).prod
    (measurePreserving_eval (fun _ : J => (volume : Measure unitInterval)) j))

theorem Keys.recovers (j : J) :
    ∀ᵐ z ∂extended ρ, K.draw j (below j z.1,K.key j z) = z.1 j :=
  ((MeasurePreserving.id _).prod (measurePreserving_eval
    (fun _ : J => (volume : Measure unitInterval)) j)).quasiMeasurePreserving.ae (K.reconstruct j)

theorem Keys.factor (h : Hierarchy ρ ω) (j : J) {B : Set (Cell J Y)}
    (hb : MeasurableSet[field Y {i | ¬ j ≤ i}] B)
    {D : Set unitInterval} (hd : MeasurableSet D) :
    extended ρ (K.key j ⁻¹' D ∩ Prod.fst ⁻¹' B) = volume D * (ρ : Measure (Cell J Y)) B := by
  have hrel := h.relative j
  rw [← below_field] at hrel
  exact hrel.innovation (measurable_pi_apply j).comap_le (field_le _ _) (below_meas j)
    (fun u => (K.mi j).comp ((show Measurable[coordinate Y j] (fun z : Cell J Y => z j) from measurable_iff_comap_le.mpr le_rfl).prodMk measurable_const)) (K.pair j) hb hd

end Szemeredi.Graph.Hierarchy
