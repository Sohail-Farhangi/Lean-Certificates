module

public import NilBohr.ComponentsQuotient
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Lie structure and connectedness of the component

Equip an open subgroup with the manifold charts of the corresponding
open set. Multiplication and inversion are smooth by the inclusion
criterion for maps whose target is an open submanifold.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Set TopologicalSpace Subgroup
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type} [Group G] [TopologicalSpace G]

/-- Normality follows by applying continuity of conjugation at the
level of connected components. -/
theorem component_normal [IsTopologicalGroup G] :
    (connectedComponentOfOne G).Normal := by
  constructor
  intro x hx a
  have hf : Continuous (fun z : G => a * z * a⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h := hf.image_connectedComponent_subset 1 (Set.mem_image_of_mem _ hx)
  change a * x * a⁻¹ ∈ connectedComponent (a * 1 * a⁻¹) at h
  rwa [mul_one,mul_inv_cancel] at h

theorem component_connected [IsTopologicalGroup G] :
    ConnectedSpace (connectedComponentOfOne G) :=
  isConnected_iff_connectedSpace.mp isConnected_connectedComponent

variable (E) [ChartedSpace E G]

include E in
theorem component_open [IsTopologicalGroup G] :
    IsOpen ((connectedComponentOfOne G : Subgroup G) : Set G) := by
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  exact isOpen_connectedComponent

variable [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Any open subgroup inherits a real Lie group structure with the
original model space. -/
theorem open_lie (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    ∃ _ : ChartedSpace E H, LieGroup 𝓘(ℝ, E) ∞ H := by
  let U : Opens G := ⟨H,ho⟩
  let : ChartedSpace E H := inferInstanceAs (ChartedSpace E U)
  let : IsManifold 𝓘(ℝ, E) ∞ H := inferInstanceAs (IsManifold 𝓘(ℝ, E) ∞ U)
  have hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : H → G) :=
    contMDiff_subtype_val (U := U)
  refine ⟨inferInstance,{ contMDiff_mul := ?_, contMDiff_inv := ?_ }⟩
  · apply (ContMDiff.subtypeVal_comp_iff U (fun p : H × H => p.1 * p.2)).mp
    exact (hi.comp contMDiff_fst).mul (hi.comp contMDiff_snd)
  · apply (ContMDiff.subtypeVal_comp_iff U (fun x : H => (x⁻¹ : H))).mp
    exact hi.inv

end NilBohr.NilSystems.Components
