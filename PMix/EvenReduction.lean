module

public import PMix.Bounds
public import PMix.OriginAction
public import PMix.Product

/-! The passage from even to odd exchanges does not require localization.
Use the whole range of admissible origins over each length vector. -/

@[expose] public section
open Set
open scoped ENNReal

namespace PMix
open Origin

theorem gain_one {n : ℕ} (hn : 2 ≤ n)
    (hs : (lengths (evenOrder n) true simultaneous).Nonempty) :
    dimH (lengths (evenOrder n) true simultaneous) + 1 ≤
      dimH (lengths (oddOrder n) true simultaneous) := by
  refine (dimH_variable_ge hs (g := fun x ↦ x 0) (fun _ hx ↦ hx.1.1 0)).trans ?_
  refine (dimH_mono ?_).trans (dimH_recover (lengths (oddOrder n) true simultaneous))
  rintro ⟨x,b⟩ ⟨⟨hx,_,hp⟩,hb,hb'⟩
  have hy := normalized hx hb hb'
  exact ⟨split x b, ⟨hy, fun _ ↦ oddOrder_genuine hn hy, transfer hx hb hb' hp⟩,
    recover_split x b⟩

/-- It suffices to handle the fixed order (d−1,0,d−2,...,1) in each even size.
The set here has no extra conditions about the discontinuities. -/
def EvenLower : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n →
    ((n+1 : ℕ) : ℝ≥0∞) ≤ dimH (lengths (evenOrder n) false simultaneous)

theorem even_lower_genuine (h : EvenLower) {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    ((n+1 : ℕ) : ℝ≥0∞) ≤ dimH (lengths (evenOrder n) true simultaneous) := by
  refine (h n hn he).trans (dimH_mono ?_)
  exact fun _ hx ↦ ⟨hx.1, fun _ ↦ evenOrder_genuine hn hx.1, hx.2.2⟩

theorem theoremA_of_even (h : EvenLower) : TheoremA := by
  apply theoremA_iff.mpr
  intro k hk
  rw [dimension_eq]
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
    have hen : Even n := by
      rw [Nat.even_iff] at he ⊢
      omega
    exact (even_lower_genuine h (by omega) hen).trans
      (le_iSup (fun π ↦ dimH (lengths π true simultaneous)) (evenOrder n))
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+3 := ⟨k-3, by omega⟩
    have hn : 2 ≤ n := by rw [Nat.odd_iff] at ho; omega
    have hen : Even n := by
      rw [Nat.odd_iff] at ho
      rw [Nat.even_iff]
      omega
    have hd := even_lower_genuine h hn hen
    have hne : (lengths (evenOrder n) true simultaneous).Nonempty := by
      by_contra! hempty
      rw [hempty, dimH_empty] at hd
      exact (not_le.mpr (by positivity : (0 : ℝ≥0∞) < ((n+1 : ℕ) : ℝ≥0∞))) hd
    refine le_trans ?_ ((gain_one hn hne).trans
      (le_iSup (fun π ↦ dimH (lengths π true simultaneous)) (oddOrder n)))
    change ((n+1+1 : ℕ) : ℝ≥0∞) ≤ _
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left hd _

end PMix
