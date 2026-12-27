module
public import Revision.UConst

/-! A product neighborhood suitable for a different first base point at each row. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Cocycle
variable {K : Type} [TopologicalSpace K] [Group K] {Z : Process}
  (α : Cocycle Z K) (A : Register)

variable [IsTopologicalGroup K]

theorem gate_product (x y : Array A K) {U : Set (Array A K)}
    (hu : U ∈ 𝓝 (normalize A (x*y))) :
    ∃ (F : Set A.Row) (V W : Set (Array A K)), F.Finite ∧ V ∈ 𝓝 (normalize A x) ∧
      W ∈ 𝓝 (twistBy A (x 0) (normalize A y)) ∧
      ∀ z w : Array A K, (∀ i ∈ F, ∃ a ∈ V, z i = a i) → w ∈ W → z*w ∈ U := by
  have e : normalize A (x*y) = normalize A x * twistBy A (x 0) (normalize A y) := by
    ext1 i
    simp [normalize,twistBy,mul_assoc]
  rw [e] at hu
  obtain ⟨P,hp,W,hw,h⟩ := mem_nhds_prod_iff.mp (continuous_mul.continuousAt hu)
  obtain ⟨F,V,hF,hV,hs⟩ := box hp
  refine ⟨F,F.pi V,W,hF,?_,hw,fun z w hz hw' => h (show (z,w) ∈ P ×ˢ W from ⟨hs _ ?_,hw'⟩)⟩
  · rw [nhds_pi]
    exact Filter.mem_pi.mpr ⟨F,hF,V,hV,Set.Subset.rfl⟩
  intro i hi
  obtain ⟨a,ha,e⟩ := hz i hi
  change z i ∈ V i
  rw [e]
  exact ha i hi

omit [TopologicalSpace K] [IsTopologicalGroup K] in
theorem conj_twist (x y : Array A K) (t : ℤ) :
    twist A t (normalize A (fun a => x 0 * y a)) =
      twistBy A (x 0) (normalize A (twist A t y)) := by
  ext1 i
  simp [twist,twistBy,normalize,mul_assoc]

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
