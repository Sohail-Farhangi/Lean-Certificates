module
public import Revision.UWSeparate

/-! Finite-dimensional operator tests separate all elements of a compact metrizable group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Spectral
open TopologicalSpace InnerProductSpace Module
open scoped ENNReal RealInnerProductSpace

structure Test (K : Type) [Group K] [TopologicalSpace K] where
  E : Type
  ring : NormedRing E
  alg : NormedAlgebra ℝ E
  fd : FiniteDimensional ℝ E
  rep : K →* E
  cont : Continuous rep
  unitary : ∀ k, ‖rep k‖ ≤ 1

attribute [instance] Test.ring Test.alg Test.fd


variable {K E : Type} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Action K E)


namespace Action
variable (W : Submodule ℝ E) (hw : ∀ g v, v ∈ W → P.A g v ∈ W)

def subrep : K →* (W →L[ℝ] W) where
  toFun g := (P.A g).toContinuousLinearMap.restrict (fun v hv => hw g v hv)
  map_one' := by
    ext1 v
    exact Subtype.ext (P.one v)
  map_mul' g h := by
    ext1 v
    exact Subtype.ext (P.mul g h v)

def test [FiniteDimensional ℝ W] : Test K where
  E := W →L[ℝ] W
  ring := inferInstance
  alg := inferInstance
  fd := inferInstance
  rep := P.subrep W hw
  cont := continuous_clm_apply.mpr fun y => (P.cont y.val).subtype_mk (fun k => hw k y y.property)
  unitary k := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact (LinearIsometry.norm_map (P.A k) v.val).le

end Action

theorem separating {G : Type} [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] {g : G} (hg : g ≠ 1) : ∃ b : Test G, b.rep g ≠ 1 := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := CompactGrid.law
  let _ : μ.IsOpenPosMeasure := by unfold μ CompactGrid.law; infer_instance
  let R := regular μ
  obtain ⟨v,hv⟩ := faithful μ hg
  obtain ⟨r,hr,y,hy,he⟩ := R.separates μ hv
  let W := R.space μ v r
  let _ : FiniteDimensional ℝ W := ContinuousLinearMap.finite_dimensional_eigenspace
    (compact_S μ _ (R.cont v)) r hr
  let h : ∀ g y, y ∈ W → R.A g y ∈ W := fun g _ h => R.inv_space μ h g
  refine ⟨R.test W h,fun hh => he ?_⟩
  change R.subrep W h g = 1 at hh
  exact congrArg (fun f : W →L[ℝ] W => (f ⟨y,hy⟩).val) hh


end Spectral

end Katznelson.Lifting
end
