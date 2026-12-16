module

public import NilBohr.AlweissOrbit
public import NilBohr.AlweissSeparation

/-! # The real annihilator of the integral relations -/

@[expose] public section
namespace NilBohr.Alweiss
open AddCircle

theorem subspace_from_span {N C : ℕ} (H : AddSubgroup (Torus N))
    (hc : IsClosed (H : Set (Torus N))) (W : Submodule ℝ (Fin N → ℝ))
    (hw : Module.finrank ℝ W ≤ C)
    (hsub : ∀ w : Fin N → ℤ, (∀ b ∈ H, ∑ j, w j • b j = 0) →
      (fun j => (w j : ℝ)) ∈ W) :
    ∃ V : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ ((Fin N → ℝ) ⧸ V) ≤ C ∧
      ∀ v ∈ V, (fun i => (v i : UnitAddCircle)) ∈ H := by
  let b := Module.finBasis ℝ W
  let F : (Fin N → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    { toFun := fun v i => ∑ j, (b i).val j * v j
      map_add' := by
        intro x y
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        ext i
        simp [Finset.mul_sum, mul_left_comm] }
  refine ⟨LinearMap.ker F, ?_, ?_⟩
  · rw [LinearEquiv.finrank_eq F.quotKerEquivRange]
    exact (Submodule.finrank_le _).trans (by simpa using hw)
  intro v hv
  by_contra hn
  obtain ⟨w, hw', hne⟩ := separate H hc _ hn
  apply hne
  let u : W := ⟨fun j => (w j : ℝ), hsub w hw'⟩
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun t => ∑ j, t.val j * v j
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r x; simp [mul_assoc, Finset.mul_sum] }
  have hz (i) : L (b i) = 0 := congrFun (LinearMap.mem_ker.mp hv) i
  have hzero : L u = 0 := by
    rw [← b.sum_repr u, map_sum]
    simp only [map_smul, hz, smul_zero, Finset.sum_const_zero]
  change ∑ j, (w j : ℝ) * v j = 0 at hzero
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  have he := congrArg q hzero
  simp only [map_sum, ← zsmul_eq_mul, map_zsmul, map_zero] at he
  exact he

end NilBohr.Alweiss
