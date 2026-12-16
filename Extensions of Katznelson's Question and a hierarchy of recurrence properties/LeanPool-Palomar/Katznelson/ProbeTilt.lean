module
public import Katznelson.ProbeTaper

/-! Status changes little horizontally because the entire raw field rotates almost by a common unit scalar. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s R L : ℕ} {q : Axis r m → ℕ}
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {u : Y → Grid q} {a : I → Y} {A J : ℕ}

variable {x x' : Grid q} {y : Y} {ε : ℝ} [∀ i, NeZero (q i)]

omit [AddCommGroup Y] in
theorem tilted (hA : 0 < A)
    (he : (4*m:ℕ)*(3/(M:ℝ))+2*d ≤ ε*A)
    (h : Horiz q s d M x x') (u : Y → Grid q) (y : Y) :
    ‖field A u x' y - ch 1 (root s) • field A u x y‖ ≤ ε := by
  have hl : ‖array (x'+u y) - ch 1 (root s) • array (x+u y)‖ ≤
      (4*m:ℕ)*(3/(M:ℝ))+2*d := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro t
    have hb := row (x+u y) h t
    rw [show x+u y+(x'-x) = x'+u y by abel] at hb
    exact hb
  rw [field,field,smul_comm (ch 1 _),← smul_sub,norm_smul,norm_inv,
    Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),mul_comm (A:ℝ)]
  exact hl.trans he

theorem moved (hA : 0 < A) (hJ : 0 < J) (hε : 0 ≤ ε)
    (he : (4*m:ℕ)*(3/(M:ℝ))+2*d ≤ ε*A)
    (h : Horiz q s d M x x') (u : Y → Grid q) (a : I → Y) (y : Y) :
    |status A J u a x' y - status A J u a x y| ≤ ε := by
  apply shift_cost hJ hε _ a y
  intro z
  have hb := (abs_norm_sub_norm_le _ _).trans (tilted hA he h u z)
  rwa [norm_smul,ch_norm,one_mul] at hb

end Katznelson.Probes
end
