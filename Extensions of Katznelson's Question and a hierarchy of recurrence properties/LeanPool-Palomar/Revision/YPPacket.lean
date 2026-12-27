module
public import Revision.YPLift
public import Revision.YPOrth

/-! Finite tuples of continuous functions transforming by a matrix and its transpose. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.HaarFrames
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open InnerProductSpace
open Spectral
structure Packet (K : Type) [TopologicalSpace K] [Group K] where
  I : Type
  finite : Fintype I
  u : I → C(K,ℝ)
  a : I → I → C(K,ℝ)
  translate : ∀ (i : I) (g k : K), u i (g*k) = ∑ j, a i j g * u j k
  reverse : ∀ (i : I) (g k : K), u i k = ∑ j, a j i g * u j (g*k)

attribute [instance] Packet.finite
variable {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
theorem lift_eigen (f : C(K,ℝ)) (r : ℝ) (hr : r ≠ 0)
    (x : Lp ℝ 2 ν) (hx : x ∈ (regular ν).space ν (embed ν f) r) : ∃ g, embed ν g = x := by
  obtain ⟨g,hg⟩ := avg_lift f x
  have he : (regular ν).avg ν (embed ν f) x = r • x := Module.End.mem_eigenspace_iff.mp hx
  exact ⟨r⁻¹ • g,by rw [map_smul,hg,he,inv_smul_smul₀ hr]⟩

variable [ν.IsOpenPosMeasure]
omit [Group K] [IsTopologicalGroup K] [ν.IsMulLeftInvariant] in
theorem embed_inj : Injective (embed ν) := by
  intro f g h
  have he : f =ᵐ[ν] g := by
    have hf : embed ν f =ᵐ[ν] f := ContinuousMap.coeFn_toLp ν f
    rw [h] at hf
    exact hf.symm.trans (ContinuousMap.coeFn_toLp ν _)
  exact DFunLike.ext' ((f.continuous.ae_eq_iff_eq ν g.continuous).mp he)

end Katznelson.Lifting.HaarFrames
end
