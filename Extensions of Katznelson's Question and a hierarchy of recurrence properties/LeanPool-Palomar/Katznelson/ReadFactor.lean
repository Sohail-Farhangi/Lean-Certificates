module
public import Katznelson.Statements

/-! The record profile passes to every continuous factor. A limit downstairs is first lifted along a further subsequence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {T : System X} {S : System Y}
    {D : Archive} {L : ℕ → ℕ} {p : Profile}

def pair (π : Factor T S) := Prod.map π.f π.f

theorem relation_map (π : Factor T S) (k : ℕ) (a : Bool) :
    MapsTo (pair π) (D.relation T k a) (D.relation S k a) := by
  intro z hz
  apply mem_iInter.mpr
  intro u
  have h : MapsTo (pair π) (D.powers T k a u) (D.powers S k a u) := by
    rintro ⟨x,y⟩ ⟨d,hd,he⟩
    change T d x = y at he
    exact ⟨_,hd,(π.intertwine d x).symm.trans (congrArg π.f he)⟩
  exact h.closure (π.cont.prodMap π.cont) (mem_iInter.mp hz u)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [MetrizableSpace Y]

theorem graph_map (π : Factor T S) (μ : ProbabilityMeasure X) (n : ℕ) :
    (graphLaw T μ n).map (pair π) = graphLaw S (μ.map π.f) n := by
  apply ProbabilityMeasure.toMeasure_injective
  have hT : Continuous (fun x => (x,T n x)) := continuous_id.prodMk (T.cont _)
  have hS : Continuous (fun y => (y,S n y)) := continuous_id.prodMk (S.cont _)
  have hc : Continuous (pair π) := π.cont.prodMap π.cont
  simp only [graphLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hc.measurable hT.measurable,Measure.map_map hS.measurable π.cont.measurable]
  exact congrArg (fun f => (μ : Measure X).map f) (funext fun x => Prod.ext rfl (π.intertwine _ x))

theorem carries_map (π : Factor T S) {μ : ProbabilityMeasure X}
    (h : Carries D T L p μ) : Carries D S L p (μ.map π.f) := by
  intro k φ hφ hk ν hv
  obtain ⟨ρ,_,ψ,hψ,hρ⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => graphLaw T μ (L (φ n))) (fun _ => mem_univ _)
  have hc : Continuous (pair π) := π.cont.prodMap π.cont
  have he : ρ.map (pair π) = ν := by
    refine tendsto_nhds_unique ((ProbabilityMeasure.continuous_map hc).tendsto ρ |>.comp hρ) ?_
    apply (hv.comp hψ.tendsto_atTop).congr'
    filter_upwards with n
    exact (graph_map π _ _).symm
  have hh := h k (φ ∘ ψ) (hφ.comp hψ.tendsto_atTop) (hψ.tendsto_atTop.eventually hk) ρ hρ
  rw [← he,ProbabilityMeasure.toMeasure_map]
  apply ae_map_iff hc.measurable.aemeasurable (D.relation_closed S k (p k)).measurableSet |>.mpr
  filter_upwards [hh] with z hz
  exact relation_map π _ _ hz

end Katznelson.Reading
end
