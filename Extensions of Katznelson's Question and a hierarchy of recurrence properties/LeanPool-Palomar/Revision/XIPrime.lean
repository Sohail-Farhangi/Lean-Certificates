module
public import Revision.XIDiagonal

/-! A pair diagonal is prime; division by its equation does not destroy a coordinate boundary condition. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

theorem atX_ne (i : I) (hg : g ≠ 0) : atX i g ≠ 0 := by
  intro he
  have h := congrArg (aeval (fun _ : I => (Polynomial.X : R))) he
  rw [on_atX,aeval_X,Polynomial.aeval_X_left,AlgHom.id_apply,map_zero] at h
  exact hg h

theorem prime_wall (h : i ≠ j) : Prime (wall i j) := by
  classical
  refine ⟨wall_ne h,?_,?_⟩
  · intro h'
    have hh := h'.map (diagonal i j)
    rw [(zero_on_wall _ _ _).mp (dvd_refl _)] at hh
    exact not_isUnit_zero hh
  intro a b
  rw [zero_on_wall,map_mul,mul_eq_zero,zero_on_wall,zero_on_wall]
  exact id

theorem boundary_after (h : i ≠ j) (l : I) (hg : g ≠ 0) {k : ℕ}
    (hd : atX l g ∣ wall i j ^ k * p) : atX l g ∣ p := by
  classical
  have hn : ¬ wall i j ∣ atX l g := by
    rw [zero_on_wall,on_atX,diagonal,rename_X]
    exact atX_ne _ hg
  obtain ⟨z,hz⟩ := hd
  have ht : wall i j ^ k ∣ atX l g * z := hz ▸ dvd_mul_right _ _
  have hz' : wall i j ^ k ∣ z := (prime_wall h).pow_dvd_of_dvd_mul_left k hn ht
  obtain ⟨s,rfl⟩ := hz'
  refine ⟨s,mul_left_cancel₀ (pow_ne_zero k (wall_ne h)) ?_⟩
  rw [hz,mul_left_comm]


end Katznelson.Substitutions
end
