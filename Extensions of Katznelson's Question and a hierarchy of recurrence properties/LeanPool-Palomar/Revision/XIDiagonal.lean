module
public import Revision.XIPartial
public import Revision.XIPermit

/-! The principal ideal of a pair diagonal and its evaluation criterion. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type}

def wall (i j : I) : M I := X i - X j

theorem wall_ne {i j : I} (h : i ≠ j) : wall i j ≠ 0 :=
  sub_ne_zero.mpr fun e => h (MvPolynomial.X_injective e)

theorem wall_diff (i j : I) (f : R) : wall i j ∣ atX i f - atX j f := diff_aeval f _ _

theorem wall_preserve (f : R) (i j : I) : wall i j ∣ plug f (wall i j) := by
  rw [wall,map_sub,plug_X,plug_X]
  exact wall_diff _ _ _

variable [DecidableEq I]
def merge (i j : I) (k : I) := if k = i then j else k
def diagonal (i j : I) : M I →ₐ[ℚ] M I := rename (merge i j)

theorem on_wall (i j : I) (p : M I) : wall i j ∣ p - diagonal i j p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [diagonal]
  | add p q h k =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add h k
  | mul_X p k h =>
    have hk : wall i j ∣ X k - diagonal i j (X k) := by
      by_cases e : k = i
      · subst k; simp [wall,diagonal,merge]
      simp [diagonal,merge,e]
    rw [map_mul]
    convert dvd_add (dvd_mul_of_dvd_right hk p)
      (dvd_mul_of_dvd_left h (diagonal i j (X k))) using 1
    ring

theorem zero_on_wall (i j : I) (p : M I) : wall i j ∣ p ↔ diagonal i j p = 0 := by
  constructor
  · rintro ⟨q,rfl⟩
    rw [map_mul,wall,map_sub]
    simp [diagonal,merge]
  intro h
  simpa [h] using on_wall i j p


end Katznelson.Substitutions
end
