module
public import Revision.XDBoth
public import Revision.XDReadout
public import Revision.XDRawSpan

/-! Identify the reconstructed, differentiated vector with the sum of honest mixed derivatives. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

variable [Fintype I] [Fintype E] [DecidableEq I] [Nonempty I]

theorem total_eq (w : I → ℕ) (q : E → I → R) (f : R)
    {K : M I} (hk : denom g I ^ margin I ∣ K) :
    assemble (K • matrix w q f) = raw f (fullForm w q) K := by
  rw [raw_perm _ _ hk]
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,Pi.smul_apply,
    smul_eq_mul,attached_all,matrix_all,← map_mul]
  refine Finset.sum_congr (by ext; simp) ?_
  intro e _
  rw [← map_sum,← map_sum]
  convert congrArg (rename e) (move_all (w ∘ e) (fun j => q j ∘ e) K f) using 3
  ext
  simp


end Katznelson.Substitutions
end
