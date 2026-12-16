module
public import Katznelson.Thin
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

section
variable {p K : ℕ} [NeZero p]

def orbit (u : Mark p K) : Set (Mark p K) := Set.range (fun t => move t u)

theorem orbit_nonempty (u : Mark p K) : (orbit u).Nonempty := ⟨_,0,rfl⟩

theorem orbit_eq (u : Mark p K) (g : ZMod p) : orbit (move g u) = orbit u := by
  ext v
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t+g,(move_add t g u).symm⟩
  rintro ⟨t,rfl⟩
  exact ⟨t-g,by simp [move_add]⟩

def pick (s : Set (Mark p K)) (h : s.Nonempty) := h.some

def anchor (u : Mark p K) : ZMod p := -Classical.choose
  (show ∃ g, move g u = pick _ (orbit_nonempty u) from (orbit_nonempty u).some_mem)

theorem anchor_spec (u : Mark p K) : move (-anchor u) u = pick _ (orbit_nonempty u) := by
  rw [anchor,neg_neg]
  exact Classical.choose_spec (show ∃ g, move g u = pick _ (orbit_nonempty u) from
    (orbit_nonempty u).some_mem)

end
section
variable {p K : ℕ} [Fact p.Prime]

theorem move_free {u : Mark p K} (h : Thin u) (b : Active u)
    {g : ZMod p} (e : move g u = u) : g = 0 := by
  by_contra hg
  have aux (n : ℕ) : move ((n : ZMod p)*g) u = u := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,← move_add,e,ih]
  have he : move 1 u = u := by simpa [inv_mul_cancel₀ hg] using aux (g⁻¹).val
  obtain ⟨t,ht⟩ := h
  obtain ⟨k,hk⟩ := b t
  exact ht k hk (mem_move.mp (by rw [he]; exact hk))

theorem anchor_eqv {u : Mark p K} (h : Thin u) (b : Active u) (g : ZMod p) :
    anchor (move g u) = anchor u + g := by
  have e : move (-anchor (move g u)) (move g u) = move (-anchor u) u := by
    rw [anchor_spec,anchor_spec]
    exact (show ∀ (s t : Set (Mark p K)) (hs : s.Nonempty) (ht : t.Nonempty),
      s = t → pick s hs = pick t ht from fun _ _ _ _ he => by subst he; rfl)
      _ _ _ _ (orbit_eq u g)
  rw [move_add] at e
  have w := congrArg (move (anchor u)) e
  rw [move_add, move_add, add_neg_cancel,move_zero] at w
  have := move_free h b w
  calc
    _ = anchor (move g u) + (anchor u + (-anchor (move g u) + g)) := by rw [this,add_zero]
    _ = _ := by abel

end

end Katznelson.Hamming
end
