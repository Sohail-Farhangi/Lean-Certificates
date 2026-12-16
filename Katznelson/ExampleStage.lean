module
public import Katznelson.ExampleLex

/-! A countable concatenation of nonempty finite stages. The indexing is unambiguous even when a stage contains just the zero word. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset

variable {S : Set Profile} (hn : S.Nonempty)

/-- start of stage m+1 in the zero-based list of batches -/
def initial (S : Set Profile) : ℕ → ℕ
  | 0 => 0
  | m+1 => initial S m + countAt S (m+1)

include hn

theorem advance : StrictMono (initial S) := strictMono_nat_of_lt_succ fun i => by
  rw [initial]
  exact Nat.lt_add_of_pos_right (many S hn _)

theorem stage (n : ℕ) : ∃ m, initial S m ≤ n ∧ n < initial S (m+1) := by
  induction n with
  | zero => exact ⟨0,le_refl _,(advance hn) (Nat.lt_succ_self 0)⟩
  | succ n ih =>
    obtain ⟨m,h₁,h₂⟩ := ih
    by_cases he : n+1 < initial S (m+1)
    · exact ⟨m,by omega,he⟩
    exact ⟨m+1,by omega,by have hu : initial S (m+1) < initial S (m+1+1) := advance hn (Nat.lt_succ_self _); omega⟩

theorem locate (n : ℕ) :
    ∃ (m : ℕ) (j : Fin (countAt S (m+1))), n = initial S m + j.val := by
  obtain ⟨m,h₁,h₂⟩ := stage hn n
  rw [initial] at h₂
  exact ⟨m,⟨n - initial S m,by omega⟩,by simp [Nat.add_sub_of_le h₁]⟩

theorem same_stage {m l : ℕ} {i : Fin (countAt S (m+1))} {j : Fin (countAt S (l+1))}
    (he : initial S m + i.val = initial S l + j.val) : m = l := by
  have hu := (advance hn).lt_iff_lt.mp (show initial S m < initial S (l+1) by
    rw [initial]; omega)
  have hv := (advance hn).lt_iff_lt.mp (show initial S l < initial S (m+1) by
    rw [initial]; omega)
  omega


theorem concatenate (hz : ZeroFill S) : ∃ p : ℕ → Profile, (∀ n, p n ∈ S) ∧
    ∀ m (i : Fin (countAt S (m+1))), p (initial S m + i.val) =
      extend (enumerate S (m+1) i).val := by
  choose a j he using locate hn
  refine ⟨fun n => extend (enumerate S (a n+1) (j n)).val,
    fun n => hz _ _ (enumerate S _ _).property,?_⟩
  intro m i
  have aux (l : ℕ) (k : Fin (countAt S (l+1))) (hk : initial S m + i.val = initial S l + k.val) :
      extend (enumerate S (l+1) k).val = extend (enumerate S (m+1) i).val := by
    have hl := same_stage hn hk
    subst l
    rw [show k = i from Fin.ext (by omega)]
  exact aux _ _ (he _)

end Katznelson.Examples
end
