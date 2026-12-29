module
public import Covers.Program
public import Covers.Robust

/-! Questions, channels and physical bands attached to a realized comparison. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Gears.UnitAt Routing Loom Stages Spin

variable {r : Specs} {S : Set Profile} {P : Plan S} {A : Factory r}

def choices (P : Plan S) : Answer.Choice S := fun t => ⟨P.atRank t,P.inside _⟩

def interval (s : Jump P A) : Interval where
  v := ⟨s.i,s.b⟩
  l := s.l
  bit := s.bit
  lt := s.before
  role := at_role s.lt.le

theorem chosen (s : Jump P A) : (interval s).Correct (choices P) :=
  congrFun (P.same s.lt.le) _

theorem pair {a d : Jump P A} (he : a.Next d) :
    Interval.Pair (interval a) (interval d) :=
  ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.2⟩

def takes (P : Plan S) (n i t : ℕ) :=
  t < Routing.start n ∧ i ≤ t ∧ P.atRank t (ask i) ≠ P.p n (ask i)

theorem takes_iff (s : Jump P A) (t : ℕ) :
    takes P s.n s.i t ↔ (interval s).armed t ∧ P.atRank t (ask s.i) ≠ s.bit := by
  refine ⟨fun h => ⟨⟨h.2.1,h.1.trans_le (Nat.le_add_right _ _)⟩,h.2.2⟩,?_⟩
  rintro ⟨⟨hi,hl⟩,hd⟩
  refine ⟨?_,hi,hd⟩
  by_contra! hn
  change t < Routing.start s.n+s.i at hl
  have ht : t-Routing.start s.n ≤ s.n := by have := s.lt; omega
  have hs := P.same ht
  rw [Nat.add_sub_of_le hn] at hs
  exact hd (congrFun hs _)

end Katznelson.Eleven
end
