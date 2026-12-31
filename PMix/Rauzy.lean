module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Labelled right Rauzy moves (§2)

A state is a pair of lists read left to right. An arrow records the winning
row and both labels; its source and target are related by *moving* the last
letter of the losing row just after the winner. This presentation keeps
the actual labels and their matrix coordinates fixed throughout a path.

The relation is deterministic given the winning sides. Each path preserves
validity (both rows list the whole alphabet without repetition). Runs with
a fixed winner are evaluated by moving a reversed suffix, one letter at a
time. Widths are not part of the combinatorial definition.
-/

@[expose] public section

namespace PMix.Rauzy

inductive Side
  | top
  | bottom
  deriving DecidableEq

structure Rows (α : Type*) where
  top : List α
  bottom : List α

structure Arrow (α : Type*) where
  side : Side
  winner : α
  loser : α

variable {α : Type*}

/-- Put the winning row first or second according to the winning side. -/
def orient : Side → List α → List α → Rows α
  | .top, a, b => ⟨a,b⟩
  | .bottom, a, b => ⟨b,a⟩

theorem orient_inj {s : Side} {a b c d : List α} (h : orient s a b = orient s c d) :
    a = c ∧ b = d := by
  cases s <;> simp_all [orient, and_comm]

def Rows.Valid (p : Rows α) : Prop :=
  p.top.Nodup ∧ p.bottom.Nodup ∧ ∀ i, i ∈ p.top ∧ i ∈ p.bottom

/-- A right move on labelled rows. The nonmembership clauses identify
the winner unambiguously even before assuming validity of the rows. -/
def Step (p : Rows α) (e : Arrow α) (q : Rows α) : Prop :=
  e.winner ≠ e.loser ∧ ∃ a b c : List α, e.winner ∉ b ∧ e.winner ∉ c ∧
    p = orient e.side (a ++ [e.winner]) (b ++ e.winner :: (c ++ [e.loser])) ∧
    q = orient e.side (a ++ [e.winner]) (b ++ e.winner :: e.loser :: c)

variable {p q r : Rows α} {e f : Arrow α}

theorem Step.perm (h : Step p e q) :
    p.top.Perm q.top ∧ p.bottom.Perm q.bottom := by
  obtain ⟨s,w,z⟩ := e
  obtain ⟨_,a,b,c,_,_,rfl,rfl⟩ := h
  have hp : (b ++ w :: (c ++ [z])).Perm (b ++ w :: z :: c) :=
    ((List.perm_append_comm (l₁ := c) (l₂ := [z])).cons w).append_left b
  cases s with
  | top => exact ⟨List.Perm.refl _, hp⟩
  | bottom => exact ⟨hp, List.Perm.refl _⟩

theorem Step.valid (h : Step p e q) (hp : p.Valid) : q.Valid :=
  ⟨h.perm.1.nodup_iff.mp hp.1, h.perm.2.nodup_iff.mp hp.2.1,
    fun i ↦ ⟨h.perm.1.mem_iff.mp (hp.2.2 i).1, h.perm.2.mem_iff.mp (hp.2.2 i).2⟩⟩

theorem Step.unique (h : Step p e q) (h' : Step p f r) (hs : e.side = f.side) :
    e = f ∧ q = r := by
  obtain ⟨s,w,z⟩ := e
  obtain ⟨s',w',z'⟩ := f
  change s = s' at hs
  subst s'
  obtain ⟨_,a,b,c,hb,hc,rfl,rfl⟩ := h
  obtain ⟨_,a',b',c',_,_,hp,rfl⟩ := h'
  change orient s (a ++ [w]) (b ++ w :: (c ++ [z])) =
    orient s (a' ++ [w']) (b' ++ w' :: (c' ++ [z'])) at hp
  obtain ⟨h₁,h₂⟩ := orient_inj hp
  obtain ⟨rfl, hw⟩ := List.append_inj' h₁ rfl
  have : w = w' := (List.cons.inj hw).1
  subst w'
  have h₂' : (b ++ w :: c) ++ [z] = (b' ++ w :: c') ++ [z'] := by
    simpa only [List.append_assoc, List.cons_append] using h₂
  obtain ⟨h₃, hz⟩ := List.append_inj' h₂' rfl
  have : z = z' := (List.cons.inj hz).1
  subst z'
  obtain ⟨rfl,_,rfl⟩ := (List.append_cons_inj_of_notMem hb hc).mp h₃
  exact ⟨rfl,rfl⟩

/-- The path is indexed by its full list of labelled arrows in reading order. -/
inductive Walk : Rows α → List (Arrow α) → Rows α → Prop
  | nil (p : Rows α) : Walk p [] p
  | cons {p q r : Rows α} {e : Arrow α} {l : List (Arrow α)} :
      Step p e q → Walk q l r → Walk p (e :: l) r

variable {l k : List (Arrow α)}

theorem Walk.append (h : Walk p l q) (g : Walk q k r) : Walk p (l ++ k) r := by
  induction h with
  | nil => exact g
  | cons hs _ ih => exact .cons hs (ih g)

theorem Walk.valid (h : Walk p l q) (hp : p.Valid) : q.Valid := by
  induction h with
  | nil => exact hp
  | cons hs _ ih => exact ih (hs.valid hp)

theorem Walk.unique (h : Walk p l q) (g : Walk p k r)
    (hs : l.map Arrow.side = k.map Arrow.side) : l = k ∧ q = r := by
  induction h generalizing k with
  | nil =>
    cases g with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp at hs
  | cons he _ ih =>
    cases g with
    | nil => simp at hs
    | cons hf htail =>
      obtain ⟨ha,hb⟩ := List.cons.inj hs
      obtain ⟨rfl,rfl⟩ := he.unique hf ha
      obtain ⟨rfl,rfl⟩ := ih htail hb
      exact ⟨rfl,rfl⟩

def arrows (s : Side) (w : α) (losers : List α) : List (Arrow α) :=
  losers.map fun z ↦ ⟨s,w,z⟩

theorem arrows_sides (s : Side) (w : α) (losers : List α) :
    (arrows s w losers).map Arrow.side = List.replicate losers.length s := by
  induction losers with
  | nil => rfl
  | cons z l ih =>
    change s :: (arrows s w l).map Arrow.side = _
    rw [ih, List.length_cons, List.replicate_succ]

/-- The losing suffix is read from right to left. Its internal order is
restored after all its letters have moved to just after the winner. -/
theorem walk_run (s : Side) (w : α) (a b c losers : List α)
    (hb : w ∉ b) (hc : w ∉ c) (hl : w ∉ losers) :
    Walk (orient s (a ++ [w]) (b ++ w :: (c ++ losers.reverse)))
      (arrows s w losers)
      (orient s (a ++ [w]) (b ++ w :: (losers.reverse ++ c))) := by
  induction losers generalizing c with
  | nil => simp [arrows, Walk.nil]
  | cons z l ih =>
    have hw : w ≠ z ∧ w ∉ l := by simpa using hl
    have hnext := ih (z :: c) (by simp [hw.1,hc]) hw.2
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine Walk.cons ?_ hnext
    refine ⟨hw.1,a,b,c ++ l.reverse,hb,by simp [hc,hw.2],?_,rfl⟩
    simp only [List.append_assoc]

section Matrices

variable (R : Type*) [CommRing R] [DecidableEq α] [Fintype α]

def Arrow.matrix (e : Arrow α) : Matrix α α R :=
  Matrix.transvection e.winner e.loser 1

def product (l : List (Arrow α)) : Matrix α α R :=
  (l.map (Arrow.matrix R)).prod

theorem product_append (l k : List (Arrow α)) :
    product R (l ++ k) = product R l * product R k := by
  simp only [product, List.map_append, List.prod_append]

end Matrices

end PMix.Rauzy
