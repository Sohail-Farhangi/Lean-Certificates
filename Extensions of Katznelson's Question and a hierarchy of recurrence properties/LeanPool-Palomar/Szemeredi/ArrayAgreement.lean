module
public import Szemeredi.ArrayIndependent

/-! # Transporting the inverse keys to a compatible witness -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph.Hierarchy

open Seeds ProbabilityTheory

variable {J Y : Type} [PartialOrder J] [MeasurableSpace Y] [Fintype J]
  {ρ ω : ProbabilityMeasure (Cell J Y)}

abbrev agreed (ρ ω : ProbabilityMeasure (Cell J Y)) (S : Set J) :=
  ∀ A, MeasurableSet[field Y S] A →
      (ω : Measure (Cell J Y)) A = (ρ : Measure (Cell J Y)) A

/-- Deterministic restrictions turn agreement at a node into agreement
on the joint lower diagram, including that node. -/
theorem agree_lower (h : Hierarchy ρ ω) (j : J) : agreed ρ ω (Iic j) := by
  let a := fun x : Cell J Y => x j
  let b := fun x : Cell J Y => fun i : Iic j => x i.val
  have ha : Measurable a := measurable_pi_apply j
  have hb : Measurable b := Measurable.of_eval fun _ => measurable_pi_apply _
  choose r mr hr hw using fun i : Iic j => h.restrict j i.val i.prop
  let f := fun y i => r i y
  have hf : Measurable f := Measurable.of_eval mr
  have hρ : b =ᵐ[(ρ : Measure (Cell J Y))] f ∘ a := by
    filter_upwards [ae_all_iff.mpr hr] with _ hx
    exact funext hx
  have hω : b =ᵐ[(ω : Measure (Cell J Y))] f ∘ a := by
    filter_upwards [ae_all_iff.mpr hw] with _ hx
    exact funext hx
  have he : (ω : Measure (Cell J Y)).map b = (ρ : Measure (Cell J Y)).map b := by
    rw [Measure.map_congr hω,Measure.map_congr hρ,← Measure.map_map hf ha,← Measure.map_map hf ha]
    exact congrArg (fun μ => Measure.map f μ) (h.agree j).symm
  have hs : field Y (Iic j) ≤ observed b := by
    rw [observed_pi]
    exact iSup_le fun i => iSup_le fun hi =>
      le_iSup (fun t : Iic j => coordinate Y t.val) ⟨i,hi⟩
  intro A hA
  obtain ⟨D,hD,rfl⟩ := measurableSet_comap.mp (hs _ hA)
  rw [← Measure.map_apply hb hD,← Measure.map_apply hb hD,he]

omit [PartialOrder J] in
theorem extend_agree {S : Set J} (h : agreed ρ ω S) {E : Set (World J Y)}
    (he : MeasurableSet E)
    (hs : ∀ v : Aux J, MeasurableSet[field Y S] ((fun x => (x,v)) ⁻¹' E)) :
    extended ω E = extended ρ E := by
  rw [Measure.prod_apply_symm he,Measure.prod_apply_symm he]
  exact lintegral_congr_ae (Eventually.of_forall fun v => h _ (hs v))

variable (K : Keys ρ)

omit [Fintype J] in
theorem Keys.meas_section {S : Set J} {j : J} (hj : j ∈ S) (v : Aux J) :
    Measurable[field Y S] (fun x => K.key j (x,v)) := by
  have hm : Measurable[field Y S] (fun x : Cell J Y => x j) :=
    measurable_iff_comap_le.mpr (le_localField (coordinate Y) hj)
  exact (K.mi j).comp (hm.prodMk (measurable_const (a := v j)))

theorem Keys.agree_local (S : Set J) (h : agreed ρ ω S)
    (A : Set (World J Y)) (ha : MeasurableSet[localField K.info S] A) :
    extended ω A = extended ρ A := by
  refine extend_agree h (localField_le _ K.info_le S _ ha) fun v => ?_
  have hle : (localField K.info S).comap (fun x => (x,v)) ≤ field Y S := by
    simp only [localField,MeasurableSpace.comap_iSup]
    refine iSup_le fun j => iSup_le fun hj => ?_
    rw [info,observed,MeasurableSpace.comap_comp]
    exact (K.meas_section hj v).comap_le
  exact hle _ ⟨A,ha,rfl⟩

theorem Keys.recovers_witness [MeasurableEq Y] (h : Hierarchy ρ ω) (j : J) :
    ∀ᵐ z ∂extended ω, K.draw j (below j z.1,K.key j z) = z.1 j := by
  rw [ae_iff]
  have hm := measurableSet_eq_fun ((K.md j).comp
    (((below_meas j).comp measurable_fst).prodMk (K.meas j)))
    ((measurable_pi_apply j).comp measurable_fst)
  refine (extend_agree (agree_lower h j) hm.compl ?_).trans (ae_iff.mp (K.recovers j))
  intro v
  let _ := field Y (Iic j)
  have hj : j ∈ Iic j := le_rfl
  have hb : Measurable[field Y (Iic j)] (below (Y := Y) j) :=
    Measurable.of_eval fun i => measurable_iff_comap_le.mpr
      (le_localField (coordinate Y) (show i.val ∈ Iic j from le_of_lt i.prop))
  exact (measurableSet_eq_fun ((K.md j).comp (hb.prodMk (K.meas_section hj v)))
    (show Measurable[field Y (Iic j)] (fun x : Cell J Y => x j) from
      measurable_iff_comap_le.mpr (le_localField (coordinate Y) hj))).compl

end Szemeredi.Graph.Hierarchy
