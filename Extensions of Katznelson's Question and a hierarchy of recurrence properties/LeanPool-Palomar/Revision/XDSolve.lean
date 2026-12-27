module
public import Revision.XDGeneric

/-! Affine annihilation of every admissible polynomial density, by induction on the number of independent variables. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

theorem solve (hg : 0 < g.natDegree) (hs : IsCoprime g (Polynomial.derivative g))
    (I : Type) [Fintype I] [Nonempty I] : Solves g I := by
  classical
  have gn : g ≠ 0 := by rintro rfl; simp at hg
  suffices ∀ n : ℕ, ∀ (J : Type) [Fintype J] [Nonempty J],
      Fintype.card J ≤ n → Solves g J from this _ I le_rfl
  intro n
  induction n with
  | zero =>
    intro J _ _ h
    exact (Nat.not_le.mpr (Fintype.card_pos (α := J)) h).elim
  | succ n ih =>
    intro J _ _ hJ w m p h
    have hI (i : J) (_ : Nonempty (Rest i)) : Solves g (Rest i) := by
      apply ih
      have ht : Fintype.card (Rest i) < Fintype.card J :=
        Fintype.card_subtype_lt (x := i) (p := fun j => j ≠ i) (not_not.mpr rfl)
      omega
    obtain ⟨E,t,q,rfl,hq⟩ := regular_decompose gn h
    obtain ⟨k,hk⟩ := reduce_high hg h.weight hq
    obtain ⟨u,hu⟩ := clear_all gn hs h hI k
    exact annihilate (hk u hu)


end Katznelson.Substitutions
end
