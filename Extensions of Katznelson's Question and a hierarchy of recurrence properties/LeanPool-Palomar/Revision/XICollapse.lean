module
public import Revision.XIContact
public import Revision.XISeparate

/-! The leading nonzero normal coefficient is again a regular density in one fewer variable. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [DecidableEq I]
theorem collapse {b : Rest i} {k : ℕ} (hg : g ≠ 0)
    (h : Regular g w m (wall i b.val ^ k*p)) (he : ¬wall i b.val ∣ p) :
    Regular g (joined w i b k) (joined m i b 0) (meetAt i b p) := by
  refine ⟨?_,?_,fun _ hl => joined_boundary hg h hl,?_⟩
  · intro l
    by_cases ht : l = b
    · subst l
      exact fun e => he (no_one h e)
    rw [joined_else w ht]
    exact h.weight _
  · intro l
    exact Nat.add_pos_left (h.mass l.val) _
  intro s t hst hs ht
  by_cases ha : s = b
  · subst s
    rw [joined_main] at hs
    have hk : k = 0 := by omega
    subst k
    rw [pow_zero,one_mul] at h
    exact pair_left h hst.symm (by omega) (by omega) (joined_zero ht)
  by_cases hb : t = b
  · subst t
    rw [joined_main] at ht
    have hk : k = 0 := by omega
    subst k
    rw [pow_zero,one_mul] at h
    exact wall_swap _ _ _ _ (pair_left h hst (by omega) (by omega) (joined_zero hs))
  exact independent_pair h ha hb hst (joined_zero hs) (joined_zero ht)


end Katznelson.Substitutions
end
