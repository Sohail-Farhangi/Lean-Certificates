module

public import IET.LocalCompact
public import IET.LocalClosed
public import IET.LocalLaw
public import IET.LocalIterate

/-!
# Compact space of minimal states with the phase law retained

The topology is the product topology of the ordinary geometric
coordinates, the roof entries, and the weak probability topology.
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory Set IET.Boundary Mixing TopologicalSpace
open scoped Topology

structure State (T : ℝ → ℝ) (ι : Type) [Fintype ι] (σ : Measure Frequency) (m c : ℝ) where
  L : Layout ι
  r : ι → ℝ
  ν : ProbabilityMeasure (Phase (ι → ℤ))
  minimal : Minimal T L r
  volume : ∑ i, L.w i * r i = m
  lower : ∀ i, c ≤ r i
  law : HasLaw T L r σ (ν : Measure _)

namespace State

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency} {m c : ℝ}

abbrev Ambient (ι : Type) [Fintype ι] :=
  (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × ProbabilityMeasure (Phase (ι → ℤ))

def coords (p : State T ι σ m c) : Ambient ι :=
  (p.L.x, p.L.y, p.L.w, p.r, p.ν)

instance : TopologicalSpace (State T ι σ m c) := TopologicalSpace.induced coords inferInstance

theorem embedding : Topology.IsEmbedding (coords (T := T) (ι := ι) (σ := σ) (m := m) (c := c)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨⟨x,y,w,_,_,_,_,_,_⟩,r,ν,_,_,_,_⟩ ⟨⟨x',y',w',_,_,_,_,_,_⟩,r',ν',_,_,_,_⟩ he
  simp only [coords, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  rfl

theorem probability_metrizable : MetrizableSpace (ProbabilityMeasure (Phase (ι → ℤ))) :=
  Clock.transform_closed.isEmbedding.metrizableSpace

instance : MetrizableSpace (State T ι σ m c) := by
  let _ := probability_metrizable (ι := ι)
  exact embedding.metrizableSpace

instance : MeasurableSpace (State T ι σ m c) := borel _
instance : BorelSpace (State T ι σ m c) := ⟨rfl⟩

theorem tendsto_iff {p : ℕ → State T ι σ m c} {q : State T ι σ m c} :
    Tendsto p atTop (𝓝 q) ↔
      Matches (fun n => (p n).L) (fun n => (p n).r) q.L q.r id ∧
      Tendsto (fun n => (p n).ν) atTop (𝓝 q.ν) := by
  rw [embedding.tendsto_nhds_iff]
  constructor
  · intro h
    exact ⟨⟨tendsto_pi_nhds.mp h.fst_nhds, tendsto_pi_nhds.mp h.snd_nhds.fst_nhds,
      tendsto_pi_nhds.mp h.snd_nhds.snd_nhds.fst_nhds,
      tendsto_pi_nhds.mp h.snd_nhds.snd_nhds.snd_nhds.fst_nhds⟩,
      h.snd_nhds.snd_nhds.snd_nhds.snd_nhds⟩
  · rintro ⟨h,hν⟩
    exact (tendsto_pi_nhds.mpr h.x).prodMk_nhds ((tendsto_pi_nhds.mpr h.y).prodMk_nhds
      ((tendsto_pi_nhds.mpr h.w).prodMk_nhds ((tendsto_pi_nhds.mpr h.time).prodMk_nhds hν)))

theorem subseq (hc : 0 < c) (p : ℕ → State T ι σ m c) :
    ∃ (q : State T ι σ m c) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (p ∘ s) atTop (𝓝 q) := by
  obtain ⟨s,L,r,hs,hm,hmin,hvol,hl⟩ := compact_minimal (K := fun n => (p n).L)
    (R := fun n => (p n).r) hc (fun n => (p n).minimal)
    (fun n => (p n).volume) (fun n => (p n).lower)
  let _ := probability_metrizable (ι := ι)
  obtain ⟨ν,t,ht,hν⟩ := CompactSpace.tendsto_subseq (fun n => (p (s n)).ν)
  have hmatch : Matches (fun n => (p (s (t n))).L) (fun n => (p (s (t n))).r) L r id :=
    ⟨fun i => (hm.x i).comp ht.tendsto_atTop, fun i => (hm.y i).comp ht.tendsto_atTop,
      fun i => (hm.w i).comp ht.tendsto_atTop, fun i => (hm.time i).comp ht.tendsto_atTop⟩
  have hlaw := hmatch.closed_law (fun n => (p (s (t n))).law) hν
  exact ⟨⟨L,r,ν,hmin,hvol,hl,hlaw⟩,s ∘ t,hs.comp ht,tendsto_iff.mpr ⟨hmatch,hν⟩⟩

instance [Fact (0 < c)] : CompactSpace (State T ι σ m c) := by
  rw [compactSpace_iff_seqCompactSpace, seqCompactSpace_iff]
  intro p _
  obtain ⟨q,s,hs,ht⟩ := subseq Fact.out p
  exact ⟨q,mem_univ _,s,hs,ht⟩

theorem continuous_x : Continuous (fun p : State T ι σ m c => p.L.x) := embedding.continuous.fst
theorem continuous_y : Continuous (fun p : State T ι σ m c => p.L.y) := embedding.continuous.snd.fst
theorem continuous_w : Continuous (fun p : State T ι σ m c => p.L.w) :=
  embedding.continuous.snd.snd.fst
theorem continuous_r : Continuous (fun p : State T ι σ m c => p.r) :=
  embedding.continuous.snd.snd.snd.fst
theorem continuous_ν : Continuous (fun p : State T ι σ m c => p.ν) :=
  embedding.continuous.snd.snd.snd.snd

end State
end IET.Chart
end
