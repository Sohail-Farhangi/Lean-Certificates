module
public import Revision.XICollapse
public import Revision.XICarry

/-! One induction call raises the diagonal vanishing order. No other inferred hypotheses are required. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

def Solves (g : R) (J : Type) [Fintype J] :=
  ∀ (w m : J → ℕ) (p : M J), Regular g w m p → ∃ v : Mix g, v.effect w p = 0

variable [DecidableEq I] [Fintype I]
theorem raise_once (hg : g ≠ 0) (b : Rest i) (ih : Solves g (Rest i))
    (h : Regular g w m p) {k : ℕ} (he : wall i b.val ^ k ∣ p) :
    ∃ u : Mix g, wall i b.val ^ (k+1) ∣ u.effect w p := by
  obtain ⟨p,rfl⟩ := he
  by_cases hd : wall i b.val ∣ p
  · exact ⟨Mix.unit _,by rw [Mix.neutral,pow_succ]; exact mul_dvd_mul_left _ hd⟩
  obtain ⟨v,hv⟩ := ih _ _ _ (collapse hg h hd)
  obtain ⟨q,hq,he⟩ := carry_mix b k w v p
  rw [hv,meet_zero] at he
  exact ⟨v,by rw [hq,pow_succ]; exact mul_dvd_mul_left _ he⟩


end Katznelson.Substitutions
end
