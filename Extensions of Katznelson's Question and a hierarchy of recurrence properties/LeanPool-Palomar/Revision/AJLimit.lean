module
public import Revision.AJStage

/-! A common limit probability, invariant under the two generators with all prescribed marginals. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
instance countable_poly : Countable Poly :=
  (AddMonoidAlgebra.coeffEquiv.injective.comp (toFinsupp_injective (R:=ℤ))).countable

structure Law (Z : Process) where
  ξ : ProbabilityMeasure (Path Z)
  mark : ∀ p : Poly, ξ.map (fun z => z p) = law Z
  invariant : ∀ v : Pair, MeasurePreserving (slide Z v) (ξ : Measure (Path Z)) (ξ : Measure (Path Z))

variable (Z : Process) [TopologicalSpace Z.Y] [MetrizableSpace Z.Y] [CompactSpace Z.Y] [BorelSpace Z.Y]

omit [MetrizableSpace Z.Y] [CompactSpace Z.Y] [BorelSpace Z.Y] in
theorem stage_eq (n : ℕ) : (run Z).orbitLaw (atTime Z 1) n = stage Z n := by
  have he (j : ℕ) : (run Z).translates (atTime Z 1) j = atTime Z ((j:ℤ)+1) := by
    change (atTime Z 1).map (slide Z (b (j:ℤ))) = _
    rw [transported,add_comm]
    rfl
  rw [System.orbitLaw,funext he]
  rfl

theorem exists_law : ∃ (J : Law Z) (φ : ℕ → ℕ), StrictMono φ ∧
    Tendsto (fun n => stage Z (φ n)) atTop (𝓝 J.ξ) := by
  obtain ⟨ξ,hi,φ,hφ,ht⟩ := (run Z).weak_limit (fun _ => atTime Z 1)
  simp_rw [stage_eq] at ht
  have hmark (p : Poly) : ξ.map (fun z => z p) = law Z := by
    have hh := ((ProbabilityMeasure.continuous_map
      (continuous_apply p : Continuous fun z : Path Z => z p)).tendsto ξ).comp ht
    simp only [Function.comp_def,stage_coord] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have step (m : ℤ) : MeasurePreserving (slide Z (m,0)) (ξ : Measure (Path Z))
      (ξ : Measure (Path Z)) := by
    have hc : Continuous (slide Z (m,0)) := continuous_pi fun _ => continuous_apply _
    have hh := ((ProbabilityMeasure.continuous_map hc).tendsto ξ).comp ht
    simp only [Function.comp_def,stage_fixed] at hh
    exact ⟨slide_meas _ _,congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hh ht)⟩
  refine ⟨⟨ξ,hmark,fun v => ?_⟩,φ,hφ,ht⟩
  have he : slide Z v = slide Z (v.1,0) ∘ (run Z) v.2 := by
    funext x
    change _ = slide Z _ (slide Z (b v.2) x)
    rw [← slide_add]
    simp [b]
  rw [he]
  exact (step _).comp (hi _)

end Joining

end Katznelson.Lifting.Averaging
end
