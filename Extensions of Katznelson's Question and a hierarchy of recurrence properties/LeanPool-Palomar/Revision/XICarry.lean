module
public import Revision.XISlope
public import Revision.XIWeight

/-! Intertwining the leading diagonal component with the action on one fewer variable. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [DecidableEq I] [Fintype I]

theorem carry (b : Rest i) (k : ℕ) (w : I → ℕ) (f : R) (p : M I) :
    ∃ q, act w f (wall i b.val ^ k*p) = wall i b.val ^ k*q ∧
      meetAt i b q = act (joined w i b k) f (meetAt i b p) := by
  obtain ⟨u,hu,hd⟩ := diagonal_derivative b f
  refine ⟨multiplier w f * u^k * plug f p,?_,?_⟩
  · rw [act_def,map_mul,map_pow,hu,mul_pow]; ring
  rw [map_mul,map_mul,map_pow,hd,meet_plug,act_def,join_weight]

theorem carry_mix (b : Rest i) (k : ℕ) (w : I → ℕ) (u : Mix g) (p : M I) :
    ∃ q, u.effect w (wall i b.val ^ k*p) = wall i b.val ^ k*q ∧
      meetAt i b q = u.effect (joined w i b k) (meetAt i b p) := by
  induction u with
  | single f _ => exact carry _ _ _ _ _
  | join s a c d ha hc hd =>
    obtain ⟨qa,ha,ea⟩ := ha
    obtain ⟨qc,hc,ec⟩ := hc
    obtain ⟨qd,hd,ed⟩ := hd
    refine ⟨qa + s • (qc-qd),?_,?_⟩
    · change a.effect w _ + s • (c.effect w _ - d.effect w _) = _
      rw [ha,hc,hd,←mul_sub,←mul_smul_comm,mul_add]
    rw [map_add,map_smul,map_sub,ea,ec,ed]
    rfl


end Katznelson.Substitutions
end
