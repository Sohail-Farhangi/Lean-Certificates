module

public import NilBohr.ComponentsKernel
public import NilBohr.ComponentsGlobal

/-! # A lattice-compatible homomorphic section of a real coordinate -/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Function Split

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Lift a real coordinate along the one-parameter subgroup of a
lattice element over 1. The coordinate of this lift is the identity,
since a continuous additive endomorphism of the reals is linear. -/
theorem adapted [ConnectedSpace G] [LocallyCompactSpace G] [T2Space G] [Group.IsNilpotent G]
    (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)] (p : Γ →* Multiplicative ℤ) (hp : Surjective p)
    (f : G →* Multiplicative ℝ) (hf : Continuous f) (he : ∀ a : Γ, (f a.val).toAdd = ((p a).toAdd : ℝ))
    (R : LocalRoots G) :
    ∃ σ : Multiplicative ℝ →* G, Continuous σ ∧ (∀ t, f (σ t) = t) ∧ ConnectedSpace f.ker ∧
      LocallyCompactSpace f.ker ∧ CompactSpace (f.ker ⧸ Γ.subgroupOf f.ker) ∧
      Nonempty (LocalRoots f.ker) ∧ Nonempty (p.ker ≃* Γ.subgroupOf f.ker) ∧
      σ (Multiplicative.ofAdd 1) ∈ Γ := by
  obtain ⟨a,ha⟩ := hp (Multiplicative.ofAdd 1)
  obtain ⟨σ,hc,hσ⟩ := R.global_one_parameter a.val
  let q : ℝ →+ ℝ :=
    { toFun := fun t => (f (σ (Multiplicative.ofAdd t))).toAdd
      map_zero' := by simp
      map_add' := fun t u => by simp }
  have hq : Continuous q := hf.comp hc
  have h1 : q 1 = 1 := by
    change (f (σ (Multiplicative.ofAdd 1))).toAdd = 1
    rw [hσ,he,ha]
    simp
  have hs (t : Multiplicative ℝ) : f (σ t) = t := by
    have hl := map_real_smul q hq t.toAdd 1
    rw [smul_eq_mul,mul_one,smul_eq_mul,h1,mul_one] at hl
    exact hl
  have hsur : Surjective (project hs) := fun x => ⟨x.val,project_id hs x⟩
  have hclosed : IsClosed (f.ker : Set G) := isClosed_eq hf continuous_const
  exact ⟨σ,hc,hs,hsur.connectedSpace (project_cont hf hc hs),hclosed.locallyCompactSpace,
    compact_kernel hp hf he hc hs,kernel_roots hf hc hs R,kernel_equiv he,hσ.symm ▸ a.property⟩

end NilBohr.NilSystems.Components
