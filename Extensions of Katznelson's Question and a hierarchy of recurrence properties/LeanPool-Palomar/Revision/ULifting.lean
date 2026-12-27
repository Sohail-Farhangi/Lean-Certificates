module
public import Revision.UQuot

/-! Lifting the simultaneous measurable returns through a compact cover detected by matrix observations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open RegisterAction Sections

variable {G D : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D]
    {T J : G} {Z Y : Process} {φ : D →* G}
    {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] {α : Cocycle Z K}

theorem lifting (hZ : Z.Ergodic) (hg : ∀ d, Good T Z (φ d)) (h : Selects φ J)
    (hk : Probed K) (p : Cover α ν Y) : Good T Y J := by
  obtain ⟨C⟩ := corner hZ hg
  intro U hu W hw l A ha F hf hs
  have hh : 0 < (Z.μ.prod ν) (p.π ⁻¹' A) := by
    rw [p.mp.measure_preimage ha.1.nullMeasurableSet]; exact ha.2
  obtain ⟨B,hb,V,hv,he⟩ := positive_core α (ha.1.preimage p.mp.measurable) hh hf
  obtain ⟨q,W',hw',hq⟩ := hk V hv
  let _ : ProperSpace q.E := FiniteDimensional.proper ℝ q.E
  let _ : CompleteSpace q.E := FiniteDimensional.complete ℝ q.E

  obtain ⟨t,ht,hw'',hu',D,hd,hd'⟩ :=
    (q.project α).simultaneous C q.model h hu hw l hb hf hs hw'
  refine ⟨t,ht,hw'',hu',p.transfer ha hf hd ?_⟩
  intro z hz
  apply he t z (hd' z hz).1
  intro f hf'
  obtain ⟨h1,h2⟩ := (hd' z hz).2 f hf'
  exact ⟨h1,hq h2⟩

end Katznelson.Lifting
end
