module

public import PMix.Geometry

/-!
# The two orders of Section 12

There are n middle letters. The permutation records the rank in the bottom
line, not the label occupying a given rank. The proofs need no parity
restriction: n ≥ 2 suffices for all source cuts to be genuine.
-/
@[expose] public section
noncomputable section

namespace PMix

/-- Bottom row n+1, 0, n, ..., 1. -/
def evenOrder (n : ℕ) : Equiv.Perm (Fin (n+2)) := by
  let f : Fin (n+2) → Fin (n+2) := fun i =>
    ⟨if i.val = 0 then 1 else if i.val = n+1 then 0 else n+2-i.val,
      by split_ifs <;> omega⟩
  refine Equiv.ofBijective f (Finite.injective_iff_bijective.mp ?_)
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  dsimp only [f] at e
  split_ifs at e <;> omega

theorem evenOrder_val (n : ℕ) (i : Fin (n+2)) :
    (evenOrder n i).val =
      if i.val = 0 then 1 else if i.val = n+1 then 0 else n+2-i.val := rfl

/-- Bottom row n+2, 0, n, ..., 1, n+1. -/
def oddOrder (n : ℕ) : Equiv.Perm (Fin (n+3)) := by
  let f : Fin (n+3) → Fin (n+3) := fun i =>
    ⟨if i.val = 0 then 1 else if i.val = n+2 then 0 else
        if i.val = n+1 then n+2 else n+2-i.val, by split_ifs <;> omega⟩
  refine Equiv.ofBijective f (Finite.injective_iff_bijective.mp ?_)
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  dsimp only [f] at e
  split_ifs at e <;> omega

theorem oddOrder_val (n : ℕ) (i : Fin (n+3)) :
    (oddOrder n i).val =
      if i.val = 0 then 1 else if i.val = n+2 then 0 else
        if i.val = n+1 then n+2 else n+2-i.val := rfl

theorem evenOrder_genuine {n : ℕ} (hn : 2 ≤ n) {x : Fin (n+2) → ℝ} (hx : Normalized x) :
    Genuine (evenOrder n) x := by
  rw [genuine_iff _ hx]
  intro i j hij
  rw [evenOrder_val, evenOrder_val]
  split_ifs <;> omega

theorem oddOrder_genuine {n : ℕ} (hn : 2 ≤ n) {x : Fin (n+3) → ℝ} (hx : Normalized x) :
    Genuine (oddOrder n) x := by
  rw [genuine_iff _ hx]
  intro i j hij
  rw [oddOrder_val, oddOrder_val]
  split_ifs <;> omega

end PMix
