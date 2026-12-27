module
public import Revision.XVRadical
public import Revision.XVInitial

/-! Squarefreeness of a nonzero generator of the congruence ideal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

variable {u : Filter ℤ} {g : R}

theorem root_square {q : R} (h : Root u (q^2)) : Root u q := by
  obtain ⟨d,hd,k⟩ := clears q
  intro m hm
  filter_upwards [h (m^2) (pow_pos hm _)] with n hn
  obtain ⟨a,ha⟩ := k n
  obtain ⟨b,hb,e⟩ := hn
  rw [Polynomial.eval_pow] at hb
  rw [Nat.cast_pow] at e
  exact square_test hd ha hb e

theorem radical_generator (h : ∀ q, Root u q ↔ g ∣ q) (hg : g ≠ 0) :
    Squarefree g := by
  rintro x ⟨z,rfl⟩
  have he : Root u ((x*z)^2) := (h _).mpr ⟨z,by ring⟩
  obtain ⟨y,hy⟩ := (h _).mp (root_square he)
  have hne : x*z ≠ 0 := by
    intro e
    exact hg (by rw [mul_assoc,e,mul_zero])
  have hy' : 1 = x * y := mul_left_cancel₀ hne (calc
    x*z*1 = x*z := mul_one _
    _ = x*x*z*y := hy
    _ = x*z*(x*y) := by ring)
  exact isUnit_of_dvd_one ⟨y,hy'⟩


end Katznelson.Layers
end
