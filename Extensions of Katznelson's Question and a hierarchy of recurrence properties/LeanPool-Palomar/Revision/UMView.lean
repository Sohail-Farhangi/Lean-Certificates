module
public import Revision.UMProject

/-! The finite-dimensional model and projection maps on arbitrary finite windows. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace
variable {K E I : Type} [Group K] [TopologicalSpace K] [NormedRing E]

structure Model (K E : Type) [Group K] [TopologicalSpace K] [NormedRing E] where
  rep : K →* E
  cont : Continuous rep
  faith : Injective rep
  unitary : ∀ k, ‖rep k‖ ≤ 1

namespace Model
variable (ρ : Model K E)

def view (B : Subgroup (I → K)) (F : Set I) : B →* (F → E) where
  toFun b i := ρ.rep (b.val i.val)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem view_cont (B : Subgroup (I → K)) (F : Set I) :
    Continuous (ρ.view B F) := continuous_pi fun i =>
  ρ.cont.comp ((continuous_apply i.val).comp continuous_subtype_val)

variable [NormedAlgebra ℝ E] [CompleteSpace E]

theorem per_slot {D : Type} [Fintype D] (v : D → E) (i : D) :
    exp v i = exp (v i) := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  exact map_exp (Pi.evalRingHom (fun _ : D => E) i) (continuous_apply i) v

variable [CompactSpace K] [IsTopologicalGroup K]

def matrix (B : Subgroup (I → K)) (hc : IsClosed (B : Set (I → K)))
    (F : Set I) [Fintype F] : MatrixSet (F → E) := by
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hc.isCompact
  exact image (ρ.view B F) (ρ.view_cont B F)

variable [FiniteDimensional ℝ E] [ProperSpace E]
theorem extend_window (B : Subgroup (I → K)) (hc : IsClosed (B : Set (I → K)))
    {F G : Set I} [Fintype F] [Fintype G] (h : F ⊆ G)
    {v : F → E} (hv : v ∈ (ρ.matrix B hc F).tangent) :
    ∃ w ∈ (ρ.matrix B hc G).tangent, ∀ i : F, w ⟨i.val,h i.property⟩ = v i := by
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hc.isCompact
  let u : (G → E) →ₗ[ℝ] F → E :=
    { toFun := fun v i => v ⟨i.val,h i.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he (x : G → E) : u (exp x) = exp (u x) := by
    ext1 i
    change exp x _ = _
    rw [per_slot,per_slot]; rfl
  obtain ⟨w,hw,he'⟩ := project (ρ.view B G) (ρ.view B F) (ρ.view_cont B G)
    (ρ.view_cont B F) u he (fun _ => rfl) hv
  exact ⟨w,hw,fun i => congrFun he' i⟩
end Model

end Curves

end Katznelson.Expressions
end
