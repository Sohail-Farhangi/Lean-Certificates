module
public import Witness.Degree

/-! Difference labels in a commutative group. A small error may have
many certificates; we need only the triangle inequality for certificates. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset

structure Gauge (L : Type) [AddCommGroup L] where
  ok : L → ℝ → Prop
  zero : ok 0 0
  mono : ∀ {x a b}, ok x a → a ≤ b → ok x b
  add : ∀ {x y a b}, ok x a → ok y b → ok (x + y) (a+b)

variable {L : Type} [AddCommGroup L]

def Rich (g : Gauge L) (l : ℕ → L) : Prop :=
  ∀ (v : L) (δ : ℝ), 0 < δ → ∀ s : Block, ∃ i ∉ s, g.ok (l i - v) δ

def lab (l : ℕ → L) (D : Block) := ∑ i ∈ D, l i

def Graphs (g : Gauge L) : Prop :=
  ∀ (v : L) (δ : ℝ), 0 < δ → ∀ (C : Type) [Finite C] [Nonempty C],
    ∃ (m : ℕ) (w : ℕ → L), ∀ z : ℕ → C,
      ∃ i j : ℕ, i < j ∧ j ≤ m ∧ z i = z j ∧ g.ok (w j - w i - v) δ

variable {g : Gauge L} {l : ℕ → L}

theorem lab_union {D E : Block} (hd : Disjoint D E) :
    lab l (D ∪ E) = lab l D + lab l E := sum_union hd

theorem increment {x y z : L} {j : ℕ} {ε : ℝ} {D E : Block} (hd : Disjoint D E)
    (h : g.ok (lab l D - (y-x)) (j * ε)) (h' : g.ok (lab l E - (z-y)) ε) :
    g.ok (lab l (D ∪ E) - (z-x)) ((↑(j+1 : ℕ)) * ε) := by
  rw [lab_union hd, show lab l D + lab l E - (z-x) =
      (lab l D - (y-x)) + (lab l E - (z-y)) by abel, Nat.cast_add_one, add_mul, one_mul]
  exact g.add h h'

def RightBlock (g : Gauge L) (l : ℕ → L) (s : Block) (v : L) (δ : ℝ) (E : Block) : Prop :=
  E.Nonempty ∧ Disjoint E s ∧ g.ok (lab l E - v) δ

namespace PET
variable {G : Type} [AddCommGroup G] {C : Type}
def MonoAt (P : Set (MapB G)) (c : G → C) (x : G) (E : Block) : Prop :=
  ∀ p ∈ P, c (x + p E) = c x

def Hit (g : Gauge L) (l : ℕ → L) (P : Set (MapB G)) (s : Block) (v : L)
    (δ : ℝ) (c : G → C) (x : G) (t : Block) : Prop :=
  ∃ E ⊆ t, RightBlock g l s v δ E ∧ MonoAt P c x E

def Finds (g : Gauge L) (l : ℕ → L) (P : Set (MapB G)) (s : Block) : Prop :=
  ∀ (v : L) (δ : ℝ), 0 < δ → ∀ (C : Type) [Finite C] [Nonempty C],
    ∃ (t : Block), s ⊆ t ∧ ∃ X : Set G, X.Finite ∧ ∀ c : G → C,
      ∃ x ∈ X, Hit g l P s v δ c x t

end PET
end Witness
