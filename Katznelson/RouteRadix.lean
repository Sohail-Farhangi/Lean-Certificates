module
public import Katznelson.RouteDiagram
public import Katznelson.GrayDigit
public import Katznelson.CarryJoin
public import Katznelson.CutLaw

/-! Place values and the three unsigned digits per rank, independent of the chosen records. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {A : Fleet}

/-- The free slot in each rank; all moving slots are already fixed. -/
structure Deck where
  F : ℕ → ℕ
  long : ∀ i, 100 < (F i:ℤ)
  mark : ℕ → ℤ → Carry.Tags
  slow : ∀ i, Carry.Quiet (F i) (mark i)

structure Digits where
  w : ℕ → ℤ
  x : ℕ → ℤ
  d : ℕ → ℤ

theorem q_large (A : Fleet) (i : ℕ) : 2000 ≤ (Q A i:ℤ) :=
  Dial.large (G:=Packet A i)

theorem q_pos (A : Fleet) (i : ℕ) : 0 < Q A i := by have := q_large A i; omega

namespace Deck
variable (E : Deck) (A : Fleet)

theorem positive (i : ℕ) : 0 < E.F i := by have := E.long i; omega

def D : ℕ → ℕ
  | 0 => 1
  | t+1 => D t * (V t * (Q A t * E.F t))

def splitAt (t : ℕ) := E.D A t * V t
def endAt (t : ℕ) := E.splitAt A t * Q A t

theorem next (t : ℕ) : E.D A (t+1) = E.endAt A t * E.F t := by
  rw [D,endAt,splitAt]; ring

theorem pos (t : ℕ) : 0 < E.D A t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih =>
    rw [D]
    exact Nat.mul_pos ih (Nat.mul_pos (v_pos t) (Nat.mul_pos (q_pos A t) (E.positive t)))

def digits (a : ℤ) : Digits :=
  ⟨fun t => Limit.raw (E.D A t) (V t) a,
    fun t => Limit.raw (E.splitAt A t) (Q A t) a,
    fun t => Limit.raw (E.endAt A t) (E.F t) a⟩

theorem split (a : ℤ) (t : ℕ) :
    a / (E.D A t:ℤ) / V t = a / (E.splitAt A t:ℤ) ∧
    a / (E.splitAt A t:ℤ) / Q A t = a / (E.endAt A t:ℤ) := by
  simp only [splitAt,endAt,Nat.cast_mul]
  exact ⟨Int.ediv_ediv_of_nonneg (by positivity),Int.ediv_ediv_of_nonneg (by positivity)⟩

end Deck

variable {S : Set Profile} (P : Plan S) (A : Fleet) (E : Deck)

def ink (z : Digits) (t : ℕ) : Carry.Tags :=
  Carry.lowTag (V t) 1 (broad t) (z.w t) +
    (Carry.highTag (Q A t) (P.answer t) (z.x t) + E.mark t (z.d t))

def stamps (n : ℕ) (z : Digits) : Carry.Tags := ∑ t ∈ range n, ink P A E z t

end Katznelson.Routing
end
