module

public import Szemeredi.NullIPWords

/-! # A finite obstruction to common right translation
For each ordered choice of two letters on different generators use two
positive words. Both have the same endpoints, and their self-pair
parities differ. The powers in different words are allowed to vary.
-/
@[expose] public section
noncomputable section
namespace Szemeredi.NullIP

variable {a b c d : Letter} {x y : F} {n m k : ℕ}

theorem Ends.pow (h : Ends x a b) (j : Link b a) (hn : 0 < n) :
    Ends (x^n) a b := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa
    | succ n =>
      rw [pow_succ]
      exact (ih (Nat.succ_pos _)).mul h j

theorem add_self (z : ZMod 2) : z+z = 0 := by
  rcases bit_cases z with rfl|rfl <;> decide

theorem Ends.q_pow (h : Ends x a b) (j : Link b a) (hn : 0 < n)
    {p : Letter × Letter} (hq : q p x = edge p b a) :
    q p (x^n) = edge p b a := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa
    | succ n =>
      rw [pow_succ,(h.pow j (Nat.succ_pos _)).q_mul h j,ih (Nat.succ_pos _),add_self,
        zero_add,hq]

theorem square_ends (a : Letter) : Ends (letter a ^ 2) a a := by
  rw [sq]
  exact (ends_letter a).mul (ends_letter a) (link_self a)

theorem q_square (a : Letter) (p : Letter × Letter) : q p (letter a ^ 2) = edge p a a := by
  rw [sq,(ends_letter a).q_mul (ends_letter a) (link_self a)]
  simp

def runs (a d : Letter) (n m : ℕ) := (letter a ^ 2)^n * (letter d ^ 2)^m

def alternating (a d : Letter) (k : ℕ) := (letter a * letter d)^k

theorem ends_runs (j : Link a d) (hn : 0 < n) (hm : 0 < m) :
    Ends (runs a d n m) a d :=
  ((square_ends a).pow (link_self _) hn).mul ((square_ends d).pow (link_self _) hm) j

theorem q_runs (j : Link a d) (hn : 0 < n) (hm : 0 < m) (p : Letter × Letter) :
    q p (runs a d n m) = edge p a a + edge p a d + edge p d d := by
  unfold runs
  rw [((square_ends a).pow (link_self _) hn).q_mul
    ((square_ends d).pow (link_self _) hm) j,
    (square_ends a).q_pow (link_self _) hn (q_square a p),
    (square_ends d).q_pow (link_self _) hm (q_square d p)]

theorem runs_outside (h : a.1 ≠ d.1) (hn : 0 < n) (hm : 0 < m) : runs a d n m ∉ B := by
  have had : a ≠ d := fun he => h (congrArg Prod.fst he)
  intro hi
  have ho := hi a d (ends_runs (link_diff h) hn hm) (link_diff h).symm
  rw [q_runs (link_diff h) hn hm] at ho
  simp [edge,had,had.symm] at ho

theorem ends_alternating (j : Link a d) (hk : 0 < k) :
    Ends (alternating a d k) a d :=
  ((ends_letter a).mul (ends_letter d) j).pow j.symm hk

theorem q_alternating (h : a.1 ≠ d.1) (hk : 0 < k) :
    q (a,a) (alternating a d k) = 0 := by
  have had : a ≠ d := fun he => h (congrArg Prod.fst he)
  have hq : q (a,a) (letter a * letter d) = edge (a,a) d a := by
    rw [(ends_letter a).q_mul (ends_letter d) (link_diff h)]
    simp [edge,had.symm]
  unfold alternating
  rw [((ends_letter a).mul (ends_letter d) (link_diff h)).q_pow (link_diff h).symm hk hq]
  simp [edge,had.symm]

/-- For a nonempty suffix x, a is its last letter. Attaching either word
places a at both ends. Exactly one parity changes. -/
theorem incompatible (hx : Ends x b a) (h : a.1 ≠ d.1) (j : Link d b)
    (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) :
    runs a d n m * x ∈ B → alternating a d k * x ∉ B := by
  intro hr ht
  have he := ends_runs (link_diff h) hn hm
  have he' := ends_alternating (link_diff h) hk
  have hp := hr a a (he.mul hx j) (link_self a)
  have hp' := ht a a (he'.mul hx j) (link_self a)
  rw [he.q_mul hx j,q_runs (link_diff h) hn hm] at hp
  rw [he'.q_mul hx j,q_alternating h hk] at hp'
  have had : a ≠ d := fun h' => h (congrArg Prod.fst h')
  simp [edge,had.symm] at hp hp'
  exact zero_ne_one (hp.symm.trans hp')

theorem partner (a b : Letter) : ∃ d, a.1 ≠ d.1 ∧ Link d b := by
  have h : ∃ i : Fin 2, a.1 ≠ i := by
    by_cases he : a.1 = 0
    · exact ⟨1,by rw [he]; decide⟩
    · exact ⟨0,he⟩
  obtain ⟨i,hi⟩ := h
  exact ⟨(i,b.2),hi,fun _ => rfl⟩

/-- No common translate works. The choice of all exponents may depend on both letters. -/
theorem obstruction (x : F)
    (h : ∀ a d : Letter, ∃ n m k : ℕ, 0 < n ∧ 0 < m ∧ 0 < k ∧
      runs a d n m * x ∈ B ∧ alternating a d k * x ∈ B) : False := by
  by_cases hx : x = 1
  · obtain ⟨n,m,_,hn,hm,_,hr,_⟩ := h (0,true) (1,true)
    rw [hx,mul_one] at hr
    exact runs_outside (a := (0,true)) (d := (1,true)) (by decide) hn hm hr
  obtain ⟨b,a,he⟩ := ends_of_ne hx
  obtain ⟨d,hd,j⟩ := partner a b
  obtain ⟨n,m,k,hn,hm,hk,hr,ht⟩ := h a d
  exact incompatible he hd j hn hm hk hr ht

end Szemeredi.NullIP
