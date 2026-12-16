module
public import Katznelson.Profiles

/-! Section 14: the word at index zero is the all-zero word. Each remaining index j designates the single one in position j. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset

abbrev Word (m : ℕ) := Fin m → Bool

def prefixWord (m : ℕ) (p : Profile) : Word m := fun i => p i.val

def extend {m : ℕ} (w : Word m) : Profile :=
  fun i => if hi : i < m then w ⟨i,hi⟩ else false

theorem read_extend {m : ℕ} (w : Word m) : prefixWord m (extend w) = w := by
  funext i
  exact dite_eq_left i.isLt

theorem zeros (m : ℕ) : prefixWord m (spot 0) = fun _ => false := by
  funext i; simp [prefixWord,spot]

theorem truncate (m j : ℕ) :
    extend (prefixWord m (spot j)) = spot (if j ≤ m then j else 0) := by
  funext i
  unfold extend prefixWord spot
  split_ifs <;> simp <;> omega

theorem trunc_eq {m j : ℕ} (hj : j ≤ m) :
    extend (prefixWord m (spot j)) = spot j := by rw [truncate,ite_eq_left hj]

def sparse (m k : ℕ) := fun i : Fin (k+1) => prefixWord m (spot i.val)

theorem sparse_inj {m k : ℕ} (hk : k ≤ m) : Function.Injective (sparse m k) := by
  intro i j he
  have h := congrArg extend he
  rw [sparse,sparse,trunc_eq (by omega : i.val ≤ m),trunc_eq (by omega : j.val ≤ m)] at h
  exact Fin.ext (spot_inj h)

end Katznelson.Examples
end
