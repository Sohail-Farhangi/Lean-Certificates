module
public import Revision.TAction
public import Covers.Four
public import Revision.DGPivot

/-! The top motion and its readout at the reserved slot. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack.Clock
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain

variable {n : ℕ}

open ShortCover
variable (i : Fin n) (M : Margin)
abbrev Wave := DualGraph.Source (root 20) 5 M.δ

def mark (p b : ℕ) : Token := Finsupp.single (p,0) (b:ℤ)

def obs (W : Wave M) (x : X n) := W.w (x.2 i (W.p,0))

theorem obs_cont (W : Wave M) : Continuous (obs i M W) :=
  W.cont.comp ((continuous_apply (W.p,0)).comp ((continuous_apply i).comp continuous_snd))

theorem marks (p b : ℕ) :
    sign (mark p b) (p,0) = pivot (p+2)^b := by simp [sign,mark]

theorem power (b : ℕ) : Spin.rot (b • root 20) = R ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [succ_nsmul,Spin.rot_add,ih,pow_succ,R]

theorem wave (W : Wave M) (b : ℕ) (hb : b ≤ 5) (x : Twin (W.p+2)) :
    dist (W.w (pivot (W.p+2)^b * x)) (R^b * W.w x) < M.δ := by
  simpa only [pow_zero,inv_one,mul_one,zero_smul,sub_zero,power] using
    W.ok 0 b (by decide) hb x

theorem target (W : Wave M) (x : X n) :
    dist (obs i M W ((J i (mark W.p 5)).home x)) (R^5 * obs i M W x) < M.δ := by
  simp only [obs,J,L_apply,key,Pi.mul_apply,single_same,marks]
  exact wave M W 5 le_rfl _

end Katznelson.Stack.Clock
end
