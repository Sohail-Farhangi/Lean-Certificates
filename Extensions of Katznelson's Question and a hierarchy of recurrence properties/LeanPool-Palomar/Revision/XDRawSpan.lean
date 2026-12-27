module
public import Revision.XDRaw

/-! Every sufficiently divisible kernel gives a vector in the span of differences. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

variable [Fintype I] [Fintype E] [Nonempty I]
theorem raw_mem (hg : g ≠ 0) (hf : Allowed g f) (w : I → ℕ) (q : E → I → R)
    {K : M I} (hK : denom g I ∣ K) :
    raw f (fullForm w q) K ∈ differences g w (∑ e, purePoly (q e)) := by
  classical
  obtain ⟨D,t,a,rfl,ha⟩ := factor_decompose _ ((pure_dvd I hg).trans hK)
  have he : raw f (fullForm w q) (∑ d, purePoly (a d)) =
      ∑ d, raw f (fullForm w q) (purePoly (a d)) := by
    simp only [raw,map_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [he]
  apply Submodule.sum_mem
  intro d _
  rw [raw_pure]
  exact full_mixed hf w q _ (ha d)


end Katznelson.Substitutions
end
