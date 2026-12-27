module
public import Revision.AUnit

/-! The nested convex hulls have the same invariant component and absorb translations from the next window. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Powers
variable (U : Powers E)

def hull (x : E) (V : Set ℤ) :=
  closure (convexHull ℝ ((fun j => U.A j x) '' V))

theorem inside (x : E) {V : Set ℤ} {j : ℤ} (h : j ∈ V) : U.A j x ∈ U.hull x V :=
  subset_closure (subset_convexHull _ _ (Set.mem_image_of_mem _ h))

theorem monotone (x : E) : Monotone (U.hull x) :=
  fun _ _ h => closure_mono (convexHull_mono (Set.image_mono h))

theorem absorb {V : Times} (hv : Windows V) (x : E) (i : ℕ) {s : ℤ}
    (hs : s ∈ V (i+1)) {y : E} (hy : y ∈ U.hull x (V (i+1))) :
    U.A s y ∈ U.hull x (V i) := by
  refine closure_minimal (t:=U.A s ⁻¹' U.hull x (V i)) ?_
    (isClosed_closure.preimage (U.A s).continuous) hy
  refine convexHull_min ?_ (((convex_convexHull ℝ _).closure).linear_preimage
    (U.A s).toLinearMap)
  rintro _ ⟨a,ha,rfl⟩
  rw [Set.mem_preimage,← U.add]
  exact U.inside _ (hv.plus _ s hs _ ha)

theorem pair {x y : E} {V : Set ℤ} (hy : y ∈ U.hull x V) {w : E} (hw : w ∈ U.fixed) :
    ⟪y,w⟫ = ⟪x,w⟫ := by
  refine closure_minimal (t:={v | ⟪v,w⟫ = ⟪x,w⟫}) ?_
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hy
  apply convexHull_min
  · rintro _ ⟨a,_,rfl⟩
    exact (congrArg (fun u => ⟪U.A a x,u⟫) (U.all hw a).symm).trans
      ((U.A a).inner_map_map _ _)
  intro u hu v hv a b _ _ hab
  change ⟪u,w⟫ = _ at hu
  change ⟪v,w⟫ = _ at hv
  change ⟪a • u + b • v,w⟫ = _
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hu,hv,← add_mul,hab,one_mul]
end Powers

end Katznelson.Lifting.Averaging
end
