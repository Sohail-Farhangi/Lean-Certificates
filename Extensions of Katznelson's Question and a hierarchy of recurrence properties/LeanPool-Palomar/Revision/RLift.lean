module
public import Revision.RCover
public import Revision.RSimultaneous
public import Revision.UWQuot

/-! Dropping ergodicity of the skew cover: lifting simultaneous measurable returns through a compact cover detected by matrix observations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



namespace Reduction
open RegisterAction

variable {G D : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D]
    {T J : G} {Z Y : Process} {φ : D →* G}
    {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] {α : Raw Z K}

theorem general_lifting (hZ : Z.Ergodic) (hg : ∀ d, Good T Z (φ d)) (h : Selects φ J)
    (p : RawCover α ν Y) : Good T Y J := by
  obtain ⟨C⟩ := corner hZ hg
  intro U hu W hw l A ha F hf hs
  have hh : 0 < (Z.μ.prod ν) (p.π ⁻¹' A) := by
    rw [p.mp.measure_preimage ha.1.nullMeasurableSet]; exact ha.2
  obtain ⟨B,hb,V,hv,he⟩ := base_core α (ha.1.preimage p.mp.measurable) hh hf
  obtain ⟨q,W',hw',hq⟩ := Spectral.peter_weyl K V hv
  let _ : ProperSpace q.E := FiniteDimensional.proper ℝ q.E
  let _ : CompleteSpace q.E := FiniteDimensional.complete ℝ q.E

  let _ : MeasurableSpace q.Q := borel q.Q
  let _ : BorelSpace q.Q := ⟨rfl⟩
  let β : Raw Z q.Q :=
    { c := fun j z => q.q (α.c j z)
      meas := fun j => q.cont.measurable.comp (α.meas j)
      add := fun i j z => by rw [α.add,map_mul] }
  obtain ⟨t,ht,hw'',hu',D,hd,hd'⟩ :=
    β.simultaneous q.model C hZ h hu hw l hb hf hs hw'
  refine ⟨t,ht,hw'',hu',p.transfer ha hf hd ?_⟩
  intro z hz
  apply he t z (hd' z hz).1
  intro f hf'
  obtain ⟨h1,h2⟩ := (hd' z hz).2 f hf'
  exact ⟨h1,hq h2⟩

end Reduction
end Katznelson.Lifting
end
