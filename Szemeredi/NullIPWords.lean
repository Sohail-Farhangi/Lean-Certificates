module

public import Szemeredi.Blocks
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Data.ZMod.Basic

/-! # Adjacent pairs in reduced words on two generators -/
@[expose] public section
noncomputable section
open FreeGroup
namespace Szemeredi.NullIP

abbrev F := FreeGroup (Fin 2)
abbrev Letter := Fin 2 × Bool

/-- Admissibility of a two-letter junction. -/
def Link (a b : Letter) : Prop := a.1 = b.1 → a.2 = b.2

instance (a b : Letter) : Decidable (Link a b) := by unfold Link; infer_instance

def flip (a : Letter) : Letter := (a.1,!a.2)

theorem link_self (a : Letter) : Link a a := fun _ => rfl

theorem Link.symm {a b : Letter} (h : Link a b) : Link b a :=
  fun he => (h he.symm).symm

theorem link_flip {a b : Letter} : Link a (flip b) ↔ a ≠ b := by
  rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;> simp [Link,flip]

theorem link_diff {a b : Letter} (h : a.1 ≠ b.1) : Link a b :=
  fun he => (h he).elim

def letter (a : Letter) : F := FreeGroup.mk [a]

@[simp] theorem toWord_letter (a : Letter) : (letter a).toWord = [a] :=
  FreeGroup.toWord_mk.trans IsReduced.singleton.reduce_eq

@[simp] theorem letter_flip (a : Letter) : letter (flip a) = (letter a)⁻¹ := by
  apply FreeGroup.toWord_injective
  simp [FreeGroup.toWord_inv,FreeGroup.invRev,flip]

structure Ends (x : F) (a b : Letter) : Prop where
  hd : x.toWord.head? = some a
  last : x.toWord.getLast? = some b

variable {x y : F} {a b c d : Letter}

theorem ends_of_ne (h : x ≠ 1) : ∃ a b, Ends x a b := by
  have hne := mt FreeGroup.toWord_eq_nil_iff.mp h
  exact ⟨_,_,List.head?_eq_some_head hne,List.getLast?_eq_some_getLast hne⟩

theorem ends_letter (a : Letter) : Ends (letter a) a a := by
  constructor <;> simp

theorem Ends.unique (h : Ends x a b) (h' : Ends x c d) : a = c ∧ b = d :=
  ⟨Option.some.inj (h.hd.symm.trans h'.hd), Option.some.inj (h.last.symm.trans h'.last)⟩

theorem Ends.inv (h : Ends x a b) : Ends x⁻¹ (flip b) (flip a) := by
  constructor <;> simp [FreeGroup.toWord_inv,FreeGroup.invRev,h.hd,h.last,flip]

theorem Ends.cyclic (h : Ends x a b) : IsCyclicallyReduced x.toWord ↔ Link b a := by
  rw [isCyclicallyReduced_iff]
  simp [isReduced_toWord,h.hd,h.last,Link]

theorem Ends.concat (h : Ends x a b) (h' : Ends y c d) (j : Link b c) :
    (x*y).toWord = x.toWord ++ y.toWord := by
  rw [FreeGroup.toWord_mul]
  apply IsReduced.reduce_eq
  apply List.isChain_append.mpr
  refine ⟨isReduced_toWord,isReduced_toWord,?_⟩
  simpa [h.last,h'.hd,Link] using j

theorem Ends.mul (h : Ends x a b) (h' : Ends y c d) (j : Link b c) :
    Ends (x*y) a d := by
  constructor
  · rw [h.concat h' j]
    exact List.mem_head?_append_of_mem_head? h.hd
  · rw [h.concat h' j]
    exact List.mem_getLast?_append_of_mem_getLast? h'.last

/-- Count occurrences with overlap. In particular a run of length three
has two adjacent pairs, not one. -/
def pairCount (p : Letter × Letter) : List Letter → ℕ
  | [] => 0
  | [_] => 0
  | u :: v :: w => (if (u,v) = p then 1 else 0) + pairCount p (v :: w)

theorem pairCount_append (p : Letter × Letter) {L M : List Letter}
    (hl : L.getLast? = some b) (hr : M.head? = some c) :
    pairCount p (L ++ M) = pairCount p L + (if (b,c) = p then 1 else 0) + pairCount p M := by
  induction L with
  | nil => simp at hl
  | cons u L ih =>
    cases L with
    | nil =>
      cases M with
      | nil => simp at hr
      | cons v M =>
        simp at hl hr
        subst b c
        simp [pairCount]
    | cons v L =>
      rw [List.getLast?_cons_cons] at hl
      simp only [List.cons_append,pairCount,List.cons_append] at *
      rw [ih hl]
      omega

def q (p : Letter × Letter) (x : F) : ZMod 2 := pairCount p x.toWord

def edge (p : Letter × Letter) (a b : Letter) : ZMod 2 :=
  if (a,b) = p then 1 else 0

theorem Ends.q_mul (h : Ends x a b) (h' : Ends y c d) (j : Link b c)
    (p : Letter × Letter) :
    q p (x*y) = q p x + edge p b c + q p y := by
  unfold q edge
  rw [h.concat h' j,pairCount_append p h.last h'.hd]
  split <;> simp

@[simp] theorem q_letter (p : Letter × Letter) (a : Letter) : q p (letter a) = 0 := by
  simp [q,pairCount]

theorem q_odd (p : Letter × Letter) (x : F) : q p x = 1 ↔ Odd (pairCount p x.toWord) := by
  rw [Nat.odd_iff,← ZMod.val_natCast]
  change q p x = 1 ↔ (q p x).val = 1
  constructor
  · intro h
    rw [h,ZMod.val_one]
  · intro h
    rw [← ZMod.natCast_zmod_val (q p x),h,Nat.cast_one]

theorem bit_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hz := z.val_lt
  rw [← ZMod.natCast_zmod_val z]
  rcases (show z.val = 0 ∨ z.val = 1 by omega) with h|h <;> simp [h]

/-- Test the coordinate from the last letter back to the first, whenever it
is admissible and the word is nonempty. -/
def B : Set F := {x | ∀ a b, Ends x a b → Link b a → q (b,a) x = 1}

theorem mem_iff (x : F) : x ∈ B ↔ x = 1 ∨ ¬ IsCyclicallyReduced x.toWord ∨
    ∃ a b, Ends x a b ∧ IsCyclicallyReduced x.toWord ∧ Odd (pairCount (b,a) x.toWord) := by
  constructor
  · intro h
    by_cases hx : x = 1
    · exact Or.inl hx
    obtain ⟨a,b,hab⟩ := ends_of_ne hx
    by_cases hc : IsCyclicallyReduced x.toWord
    · exact Or.inr (Or.inr ⟨a,b,hab,hc,(q_odd _ _).mp (h a b hab (hab.cyclic.mp hc))⟩)
    · exact Or.inr (Or.inl hc)
  · rintro (rfl|hc|⟨a,b,hab,_,ho⟩) u v huv j
    · have := huv.hd
      simp at this
    · exact (hc (huv.cyclic.mpr j)).elim
    · obtain ⟨rfl,rfl⟩ := hab.unique huv
      exact (q_odd _ _).mpr ho

theorem outside (h : x ∉ B) :
    ∃ a b, Ends x a b ∧ Link b a ∧ q (b,a) x = 0 := by
  by_contra hn
  apply h
  intro u v huv j
  exact (bit_cases _).resolve_left (fun h0 => hn ⟨u,v,huv,j,h0⟩)

end Szemeredi.NullIP
