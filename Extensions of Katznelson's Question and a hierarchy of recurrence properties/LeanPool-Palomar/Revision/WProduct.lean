module
public import Revision.WOrbit
public import Revision.WClosed

/-! An ergodic law is the pushforward of the selected section times Haar on its stabilizer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

namespace Generic.Right
variable {X K : Type} [TopologicalSpace X] [Group K] [MetricSpace K]
    {T : System X} [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
    (s : Right T K) {μ : ProbabilityMeasure X}
variable {Y : Type} [MeasurableSpace Y]
    {π : X → Y} {ν : Measure Y}
variable [IsTopologicalGroup K] [SecondCountableTopology K]

theorem averaged (hm : MeasurePreserving π (μ:Measure X) ν)
    {b : Y → X} (hb : Measurable b) (he : ∀ᵐ x ∂(μ:Measure X),
      ∃ k : s.stabilizer μ, s.act k (b (π x)) = x)
    [MeasurableSpace (s.stabilizer μ)] [BorelSpace (s.stabilizer μ)]
    (η : Measure (s.stabilizer μ)) [IsProbabilityMeasure η] [η.IsMulLeftInvariant] :
    MeasurePreserving (fun y : Y × (s.stabilizer μ) => s.act y.2 (b y.1))
      (ν.prod η) (μ : Measure X) := by
  let F : Y × (s.stabilizer μ) → X := fun y => s.act y.2 (b y.1)
  let G : X × (s.stabilizer μ) → X := fun p => s.act p.2 p.1
  have hg : Continuous G := s.cont.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  have hf : Measurable F := hg.measurable.comp ((hb.comp measurable_fst).prodMk measurable_snd)
  refine ⟨hf,Measure.ext fun A ha => ?_⟩
  rw [Measure.map_apply hf ha,← (hm.prod (MeasurePreserving.id η)).measure_preimage
    (hf ha).nullMeasurableSet]
  have eq : ((μ:Measure X).prod η) (G ⁻¹' A) = (μ:Measure X) A := by
    rw [Measure.prod_apply_symm (hg.measurable ha)]
    have aux (k : s.stabilizer μ) : (μ:Measure X) ((fun x => (x,k)) ⁻¹' (G ⁻¹' A)) =
        (μ:Measure X) A := by
      have hk := congrArg ProbabilityMeasure.toMeasure k.property
      rw [ProbabilityMeasure.toMeasure_map] at hk
      exact (show MeasurePreserving (s.act k) (μ:Measure X) (μ:Measure X) from
        ⟨(s.continuous _).measurable,hk⟩).measure_preimage ha.nullMeasurableSet
    simp only [aux,lintegral_const,measure_univ,mul_one]
  conv_rhs => rw [← eq]
  rw [Measure.prod_apply ((hm.prod (MeasurePreserving.id η)).measurable (hf ha)),
    Measure.prod_apply (hg.measurable ha)]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  obtain ⟨k,hk⟩ := hx
  change η {u : s.stabilizer μ | s.act u (b (π x)) ∈ A} =
    η {u : s.stabilizer μ | s.act u x ∈ A}
  conv_rhs => rw [← hk]
  simpa only [Set.preimage_ofPred_eq,Subgroup.coe_mul,s.mul] using
    (measure_preimage_mul η k {u : s.stabilizer μ | s.act u (b (π x)) ∈ A}).symm

end Generic.Right

end Katznelson.Lifting
end
