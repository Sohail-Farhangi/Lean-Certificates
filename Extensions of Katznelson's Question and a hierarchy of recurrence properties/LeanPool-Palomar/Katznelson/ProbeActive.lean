module
public import Katznelson.ProbeTaper

/-! If the taper can be visible at either endpoint, both endpoint charges are controlled by the enlarged test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s R L : ℕ} {q : Axis r m → ℕ}
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {u : Y → Grid q} {a : I → Y} {A J : ℕ}

theorem active {x : Grid q} {y : Y} (hA : 0 < A) (hJ : 0 < J)
    (h : status A J u a x y < 4) :
    Active (4*A) (4*J) u a (x,y) := by
  obtain ⟨v,hv⟩ := realizes (h.trans (by norm_num : (4:ℝ) < 6))
  rw [hv,charge] at h
  let z := y+span v a
  refine ⟨v,?_,?_⟩
  · have hh : (length v:ℝ) / J ≤ 4 :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans h.le
    have hb := (div_le_iff₀ (by positivity : (0:ℝ) < J)).mp hh
    exact_mod_cast hb
  have hh : ‖field A u x z‖ ≤ 4 :=
    (le_add_of_nonneg_right (by positivity)).trans h.le
  rw [field,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),mul_comm] at hh
  intro t
  exact (norm_le_pi_norm (array (x+u z)) t).trans (by push_cast; exact hh)

theorem both_active {x : Grid q} {y : Y} {i : I} (hA : 0 < A) (hJ : 0 < J)
    (h : status A J u a x y < 3 ∨ status A J u a x (y+a i) < 3) :
    Active (4*A) (4*J) u a (x,y) ∧ Active (4*A) (4*J) u a (x,y+a i) := by
  have hh := (vertical_cost A u a x y hJ i).trans
    (div_le_self (by norm_num) (show 1 ≤ (J:ℝ) by exact_mod_cast hJ))
  rw [abs_sub_le_iff] at hh
  constructor <;> apply active hA hJ <;> rcases h with h|h <;> linarith

end Katznelson.Probes
end
