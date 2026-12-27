module

public import Szemeredi.MomentsTraceAux
public import Szemeredi.MomentsEntrance

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
namespace Szemeredi.Moments.Trace
open Szemeredi.Graph (Generator Joining)

variable {Ω Ω' X Y : Type*} {L : MeasurableSpace Ω}
  [mo : MeasurableSpace Ω] [mo' : MeasurableSpace Ω']
  [mx : MeasurableSpace X] [my : MeasurableSpace Y]
  {μ : Measure Ω} {π : Measure Ω'} {ρ : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
  {W V : Ω → X} {U : Ω' → X} {A : Ω' → Y} {B : Ω → Y} {C : Set (Set Y)}


/-! ## Finite subgrids of a countable experiment -/

def LocalAuxiliary (hW : Measurable W) (hV : MeasurePreserving V μ ρ) (E : Set Ω) : Prop :=
  ∃ L : {L : MeasurableSpace Ω // L ≤ mo}, mx.comap W ≤ L.val ∧ MeasurableSet[L.val] E ∧
    Auxiliary L.property hW hV

omit [IsProbabilityMeasure ρ] in
theorem auxiliary_local {hW : Measurable W} {hV : MeasurePreserving V μ ρ}
    (hB : Measurable B) (hc : Generator C)
    (ha : ∀ T ∈ C, LocalAuxiliary hW hV (B ⁻¹' T)) :
    Auxiliary (hW.prodMk hB).comap_le hW hV := by
  intro e
  let u := pull hV e
  let r := fun t => (W t, B t)
  let c := Set.image2 (· ×ˢ ·) {S : Set X | MeasurableSet S} C
  have hg : generateFrom c = Prod.instMeasurableSpace :=
    generateFrom_eq_prod generateFrom_measurableSet hc.generate.symm
      isCountablySpanning_measurableSet ⟨fun _ => univ, fun _ => hc.univ_mem, by ext; simp⟩
  have hp : IsPiSystem c := isPiSystem_measurableSet.prod hc.pi
  have hu : univ ∈ c := ⟨univ, MeasurableSet.univ, univ, hc.univ_mem, univ_prod_univ⟩
  have hgen : MeasurableSpace.comap r Prod.instMeasurableSpace = generateFrom (Set.preimage r '' c) :=
    (congrArg (MeasurableSpace.comap r) hg.symm).trans comap_generateFrom
  have hle : mx.comap W ≤ MeasurableSpace.comap r Prod.instMeasurableSpace :=
    comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl
  have hfix := Q_fix (hW.prodMk hB).comap_le ((Q_base hW.comap_le u).mono hle)
  refine Eq.trans ?_ hfix
  refine separate_of_generator (hW.prodMk hB).comap_le hgen (hp.comap r)
    ⟨univ, hu, preimage_univ⟩ ?_
  rintro _ ⟨_, ⟨S, hs, T, ht, rfl⟩, rfl⟩
  obtain ⟨L, hw, hb, hi⟩ := ha T ht
  have hs' : MeasurableSet S := hs
  have hm : MeasurableSet[L.val] (r ⁻¹' (S ×ˢ T)) :=
    MeasurableSet.inter (hw _ ⟨S, hs', rfl⟩) hb
  exact ⟨L.property _ hm, (innerQ_of_base L.property u (ind_base _ hm 1)).symm.trans
    (congrArg (fun x => ⟪x, ind μ (L.property _ hm) 1⟫) (hi e))⟩

omit mo in
theorem observed_pair : Measurable[MeasurableSpace.comap (fun t => (W t, B t)) Prod.instMeasurableSpace] B :=
  measurable_snd.comp (comap_measurable _)

theorem lift_projection {x : Ω' → Ω} (hx : MeasurePreserving x π μ)
    (hw : Measurable W) (a : H μ) :
    Q (hw.comp hx.measurable).comap_le (pull hx a) = pull hx (Q hw.comap_le a) := by
  rw [same_field (hN := (comap_mono hw.comap_le).trans hx.measurable.comap_le)
    comap_comp.symm]
  exact pull_cond hx hw.comap_le a

omit [IsProbabilityMeasure ρ] in
theorem LocalAuxiliary.lift {hW : Measurable W} {hV : MeasurePreserving V μ ρ}
    {E : Set Ω} (hi : LocalAuxiliary hW hV E)
    {x : Ω' → Ω} (hx : MeasurePreserving x π μ) :
    LocalAuxiliary (hW.comp hx.measurable) (hV.comp hx) (x ⁻¹' E) := by
  obtain ⟨L, hw, he, ha⟩ := hi
  refine ⟨⟨L.val.comap x, (MeasurableSpace.comap_mono L.property).trans hx.measurable.comap_le⟩, ?_, ⟨E, he, rfl⟩, ?_⟩
  · rw [← comap_comp]
    exact comap_mono hw
  intro a
  rw [← pull_comp hx hV, pull_cond hx L.property, lift_projection hx hW, ha]

omit [IsProbabilityMeasure ρ] in
theorem lift_indicator {x : Ω' → Ω} (hx : MeasurePreserving x π μ) (hw : Measurable W)
    {T : Set Ω} (ht : MeasurableSet T) {f : H ρ} {hv : MeasurePreserving V μ ρ}
    (h : Q hw.comap_le (ind μ ht 1) = pull hv f) :
    Q (hw.comp hx.measurable).comap_le (ind π (ht.preimage hx.measurable) 1) =
      pull (hv.comp hx) f := by
  rw [← pull_ind (hx := hx) ht, lift_projection hx hw, h, pull_comp]

end Szemeredi.Moments.Trace
