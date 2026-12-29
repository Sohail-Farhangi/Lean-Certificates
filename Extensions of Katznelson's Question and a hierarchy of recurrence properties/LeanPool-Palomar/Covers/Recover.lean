module
public import Covers.Catalog

/-! A forced zero cannot be read as an eventual one. Antichain coding then gives equality. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal


set_option synthInstance.maxSize 1024

def Antichain (S : Set Profile) := ∀ x y : S, (∀ k, x.val k = false → y.val k = false) → x = y
variable {B} {γ : ℕ → ℝ≥0∞} {C : B.Film} {μ : ProbabilityMeasure C.M} {p q : S}

theorem lag_bound (h : Assigned C γ p μ) {i : ℕ} (hp : p.val (ask i) = true) :
    (graphLaw C.move μ (B.labels.L i) : Measure (C.M × C.M)) (B.memLag C)ᶜ ≤ γ i := by
  have hb := h.2 i
  have hm : MeasurableSet {x : D.X | profile i x ≠ Belief.Law.point p} :=
    (isOpen_ne_fun (profile_cont _) continuous_const).measurableSet
  rw [down,ProbabilityMeasure.map_apply' _ (B.origin_cont C).measurable.aemeasurable hm] at hb
  have hx : Continuous (fun x => (x,C.move (B.labels.L i) x)) :=
    continuous_id.prodMk (C.move.cont _)
  rw [graphLaw,ProbabilityMeasure.map_apply' _ hx.measurable.aemeasurable (B.lag_closed C).measurableSet.compl]
  refine le_trans (measure_mono ?_) hb
  intro z hne
  exact fun hq => hne (B.observed C hp (z:=z) hq)

theorem Classifies.recover (H : B.Classifies γ) (hs : Antichain S)
    (h : Assigned C γ p μ) (hg : Good B.labels.log C.move B.labels.L q.val μ) : q = p := by
  refine hs q p fun k hk => Bool.eq_false_iff.mpr fun hp => ?_
  obtain ⟨φ,hφ,he,ν,hν⟩ := graph_cluster
    (B.labels.directed B.positive).repeatQ C.move μ B.labels.L k
  have ht : Tendsto (fun n => (graphLaw C.move μ (B.labels.L (φ n)) :
      Measure (C.M × C.M)) (B.memLag C)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (H.decay.comp hφ)
      (Eventually.of_forall (fun _ => zero_le))
    filter_upwards [he] with n hn
    apply lag_bound h
    change ask (φ n) = k at hn
    rwa [hn]
  have ha : (ν : Measure (C.M × C.M)) (B.memLag C)ᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν
      (B.lag_closed C).isOpen_compl).trans ht.liminf_eq.le)
  have hb : ∀ᵐ z ∂(ν:Measure (C.M × C.M)), z ∈ B.memLag C := ha
  obtain ⟨z,hz,hz'⟩ := ((hg 0 k φ hφ he ν hν).and hb).exists
  rw [hk] at hz
  exact Charts.disjoint B.C (B.contained C k hz) hz'

end Katznelson.Eleven.Tempo
end
