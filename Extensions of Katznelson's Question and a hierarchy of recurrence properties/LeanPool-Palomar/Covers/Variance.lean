module
public import Covers.Drive
public import Katznelson.GateTurn
public import Katznelson.Hopf

/-! The four phases give a variance increment equal to half the squared covariance. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Spin Belief Belief.Law FiniteRotation

def uncertainty (q : ℝ) := q * (1-q)

theorem plus_minus (s : Torus) :
    (coin (root 2 + s)).val = -(coin s).val := by
  simp [coin,ch_add',Palette.half]

theorem phase_pair (s : Torus) :
    (coin s).val^2 + (coin (root 4 + s)).val^2 = 1 := by
  have h := congrArg (· ^ (2:ℕ)) (ch_norm 1 s)
  rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at h
  simp only [coin,ch_add',Tower.quarter,Complex.mul_re,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_sub,sq,neg_mul_neg]
  exact h

theorem rotation_mean (s : Torus) (q c : ℝ) :
    uncertainty (q + (coin s).val*c) + uncertainty (q + (coin (root 2+s)).val*c) +
      uncertainty (q + (coin (root 4+s)).val*c) +
      uncertainty (q + (coin (root 2+(root 4+s))).val*c) =
      4*uncertainty q - 2*c^2 := by
  rw [plus_minus,plus_minus (root 4+s)]
  unfold uncertainty
  linear_combination -2*c^2 * phase_pair s

end Katznelson.Eleven
end
