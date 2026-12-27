module
public import Revision.XIStable

/-! Weight one cannot appear: a simple collision of two zero-weight positions must vanish to second order. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

theorem first_order (h : Regular g w m (wall i j * p)) (hne : i ≠ j)
    (hi : w i = 0) (hj : w j = 0) : wall i j ∣ p := by
  classical
  have he := h.collision i j hne hi hj
  have ht : transverse m i j (wall i j*p) =
      ((m i : M I)+m j)*p + wall i j * transverse m i j p := by
    simp only [transverse,pderiv_mul,wall,map_sub,pderiv_X_self,pderiv_X_of_ne hne,
      pderiv_X_of_ne hne.symm]
    ring
  rw [ht] at he
  have hd := (dvd_add_left (dvd_mul_right (wall i j) (transverse m i j p))).mp he
  rw [zero_on_wall,map_mul,map_add,map_natCast,map_natCast,← Nat.cast_add] at hd
  have ha : m i + m j ≠ 0 := (Nat.add_pos_left (h.mass i) _).ne'
  rw [zero_on_wall]
  exact (mul_eq_zero.mp hd).resolve_left (Nat.cast_ne_zero.mpr ha)


end Katznelson.Substitutions
end
