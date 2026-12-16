module
public import Katznelson.Reversal

/-! Reduction of the sharp four-color conclusion to the compact system,
without assuming that this auxiliary system is minimal. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Set TopologicalSpace Function

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : System X} {R : Set ℕ}

theorem System.restrict_unique (hu : ∃! μ, T.InvariantLaw μ)
    {A : Set X} (hn : A.Nonempty) (hc : IsClosed A) (hi : T.Invariant A) :
    ∃! μ, (T.Restricted A hi).InvariantLaw μ := by
  have : Nonempty A := hn.to_subtype
  have : CompactSpace A := isCompact_iff_compactSpace.mp hc.isCompact
  have h (μ : ProbabilityMeasure A) (hm : (T.Restricted A hi).InvariantLaw μ) :
      T.InvariantLaw (μ.map Subtype.val) := by
    intro j
    refine ⟨(T.cont j).measurable,?_⟩
    have hj := (hm j).map_eq
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (T.cont _).measurable
      measurable_subtype_coe]
    have he : T j ∘ (Subtype.val : A → X) =
        Subtype.val ∘ (T.Restricted A hi) j := rfl
    rw [he,← Measure.map_map measurable_subtype_coe
      ((T.Restricted A hi).cont _).measurable,hj]
  obtain ⟨ν,hν⟩ := (T.Restricted A hi).invariant_exists
  refine ⟨ν,hν,fun ρ hρ => ?_⟩
  have he := hu.unique (h ρ hρ) (h ν hν)
  exact ProbabilityMeasure.toMeasure_injective
    ((MeasurableEmbedding.subtype_coe hc.measurableSet).map_injective
      (congrArg ProbabilityMeasure.toMeasure he))

theorem reversal_implies_four [Nonempty X] (H : Reversal T R)
    (hu : ∃! μ, T.InvariantLaw μ) (h0 : 0 ∉ R)
    (h4 : ∀ r ∈ R, 4 ∣ r) (hb : Bohr R) : ∃ Y, FourWitness R Y := by
  have hi : T.Invariant univ := fun _ _ _ => trivial
  obtain ⟨A,_,hn,hc,hA,hm⟩ := System.min_inside univ_nonempty isClosed_univ hi
  have : Nonempty A := hn.to_subtype
  have : CompactSpace A := isCompact_iff_compactSpace.mp hc.isCompact
  exact (H.restrict hA).binary hm (System.restrict_unique hu hn hc hA) h0 h4 hb

theorem FourWitness.exactly_four {Y : Binary} (h : FourWitness R Y) : ChromaticNumber R 4 := by
  obtain ⟨_,_,hb,_,hc,_,hr⟩ := h
  refine ⟨?_,fun q hq => hb.no_three (by omega)⟩
  by_contra hco
  exact hr (System.cover_translate_return hco ⟨fun i => i.val,hc⟩)

/-- Corollary 4.1 given the sharp four-translate construction. -/
theorem exact_minima_of_four (h : FourTranslates) {d : ℕ} (hd : 0 < d) :
    LeastColors (fun S => BohrRank S d) 4 ∧ LeastColors (FiniteTest d) (min (d+1) 4) := by
  obtain ⟨R,Y,hY⟩ := h
  exact chromatic_minima hY.2.2.1 hY.exactly_four.1 hY.1 hd

end Katznelson
end
