module
public import Revision.XDOutput
public import Revision.XIPointwise

/-! The generic reconstruction lemma: a uniform order forces membership in the difference span. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

variable [Fintype I] [Fintype E] [Nonempty I]

theorem reduce_high (hg : 0 < g.natDegree) (hw : ∀ i, w i ≠ 1)
    (hd : ∀ e i, w i = 0 → g ∣ q e i) :
    ∃ n : ℕ, ∀ u : Mix g,
      denom g I ^ n ∣ u.effect w (∑ e, purePoly (q e)) →
      u.effect w (∑ e, purePoly (q e)) ∈ differences g w (∑ e, purePoly (q e)) := by
  classical
  have gn : g ≠ 0 := by rintro rfl; simp at hg
  obtain ⟨n,hn⟩ := reconstruct gn w q (margin I)
  refine ⟨n,?_⟩
  intro u hu
  have he := output_mem gn _ _ (hn _ (eval_target_mix hg hw hd u) (target_dvd _ _ hu))
  rw [on_target] at he
  have hp : (Fintype.card (Equiv.Perm I) : ℚ) ≠ 0 := by positivity
  exact (Submodule.smul_mem_iff _ hp).mp he


end Katznelson.Substitutions
end
