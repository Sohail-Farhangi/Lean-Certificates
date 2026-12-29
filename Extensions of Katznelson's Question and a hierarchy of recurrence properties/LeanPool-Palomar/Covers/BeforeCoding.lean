module
public import Covers.Recover
public import Covers.Assign

/-! Profile reading directly on the underlying compact space, before coding. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}

set_option synthInstance.maxSize 1024

def zeroTest (B : Tempo D) := {z : D.X × D.X | First B.C (D.eye z.1) (D.eye z.2)}
def lagTest (B : Tempo D) := {z : D.X × D.X | Second B.C (D.eye z.1) (D.eye z.2)}

theorem zero_rel (B : Tempo D) (k : ℕ) :
    (B.labels.log 0).relation B.flow k false ⊆ B.zeroTest := by
  intro w hw
  have hc : IsClosed B.zeroTest :=
    first_closed _ (D.eye_cont.comp continuous_fst) (D.eye_cont.comp continuous_snd)
  refine closure_minimal ?_ hc (mem_iInter.mp hw 0)
  rintro ⟨x,y⟩ ⟨n,⟨_,⟨s,_,rfl⟩,_,hs,_,rfl⟩,he⟩
  change B.flow _ x = y at he
  subst y
  exact B.first s hs _

theorem lag_isClosed (B : Tempo D) : IsClosed B.lagTest :=
  second_closed _ (D.eye_cont.comp continuous_fst) (D.eye_cont.comp continuous_snd)

theorem lag_error {p : S} (h : Accurate D err p μ) {i : ℕ} (hp : p.val (ask i) = true) :
    (graphLaw B.flow μ (B.labels.L i) : Measure (D.X × D.X)) B.lagTestᶜ ≤ err i := by
  have hx : Continuous (fun x => (x,B.flow (B.labels.L i) x)) :=
    continuous_id.prodMk (B.flow.cont _)
  rw [graphLaw,ProbabilityMeasure.map_apply' _ hx.measurable.aemeasurable B.lag_isClosed.measurableSet.compl]
  refine le_trans (measure_mono ?_) (h i)
  intro x hne he
  apply hne
  apply B.second i x
  change (profile i x).mass _ = _
  change profile i x = Belief.Law.point p at he
  rw [he]
  change Belief.Law.hit p.val (Belief.Law.bit (ask i) false) = 0
  exact Belief.Law.hit_no (by simp [hp])

theorem recognized {q p : S} (hs : Antichain S) (h : Accurate D err p μ)
    (hg : Good B.labels.log B.flow B.labels.L q.val μ) : q = p := by
  refine hs q p fun k hk => Bool.eq_false_iff.mpr fun hp => ?_
  obtain ⟨φ,hφ,he,ν,hν⟩ := graph_cluster
    (B.labels.directed B.positive).repeatQ B.flow μ B.labels.L k
  have ht : Tendsto (fun n => (graphLaw B.flow μ (B.labels.L (φ n)) :
      Measure (D.X × D.X)) (B.lagTest)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (err_lim.comp hφ)
      (Eventually.of_forall (fun _ => zero_le))
    filter_upwards [he] with n hn
    apply lag_error h
    change ask (φ n) = k at hn
    rwa [hn]
  have ha : (ν : Measure (D.X × D.X)) (B.lagTest)ᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν
      (B.lag_isClosed).isOpen_compl).trans ht.liminf_eq.le)
  have hb : ∀ᵐ z ∂(ν:Measure (D.X × D.X)), z ∈ B.lagTest := ha
  obtain ⟨z,hz,hz'⟩ := ((hg 0 k φ hφ he ν hν).and hb).exists
  rw [hk] at hz
  exact Charts.disjoint B.C (B.zero_rel k hz) hz'

/-- The profiles here are encoded by a bit and its complement. No restriction
on the original compact profile set is needed (see recode). -/
theorem lemma28_1 (hs : IsClosed S) (ha : Antichain S) {q : S}
    (he : B.flow.ErgodicLaw μ) (hg : Good B.labels.log B.flow B.labels.L q.val μ) :
    ∀ᵐ x ∂(μ : Measure D.X), ∀ᶠ i in atTop, profile i x = Belief.Law.point q := by
  obtain ⟨p,hp,h⟩ := stable_assignment hs he
  rw [recognized ha h hg]
  exact hp

end Katznelson.Eleven.Tempo
end
