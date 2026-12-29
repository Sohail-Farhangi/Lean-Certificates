module
public import Covers.Daily

/-! A sampling family uses only the free directions, never the four reserved coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

structure Grid where
  I : Type
  [ft : Fintype I]
  [inb : Nonempty I]
  q : I → Dial
  low : ∀ i j, j < 4 → q i j = 0

attribute [instance] Grid.ft Grid.inb

def idle : Grid where
  I := Unit
  q _ := 0
  low _ _ _ := rfl

def tick (a : Slot) (t : Torus) : Dial :=
  fun i => if i = slotNo a then t else 0

def extra (a : Slot) (m : ℕ) (hm : 0 < m) : Grid where
  I := Fin m
  inb := ⟨⟨0,hm⟩⟩
  q i := tick a (i.val • root m)
  low _ _ hj := ite_eq_right (ne_of_lt (hj.trans_le (slotNo_ge a)))

def Grid.pair (s r : Grid) : Grid where
  I := s.I × r.I
  q i := s.q i.1 + r.q i.2
  low i j hj := by rw [Pi.add_apply,s.low _ _ hj,r.low _ _ hj,add_zero]

def Grid.view (s : Grid) (F : Refresh) (f : Locks → ℝ) (d : Dial) (k : Locks) :=
  avg fun i => f (k * fill F (d + s.q i))

theorem Grid.pair_view (s r : Grid) (F : Refresh) (f : Locks → ℝ) (d : Dial) (k : Locks) :
    (s.pair r).view F f d k = avg (fun i => r.view F f (d+s.q i) k) := by
  unfold Grid.view
  change avg (fun i : s.I × r.I => f (k * fill F (d + (s.q i.1 + r.q i.2)))) = _
  rw [avg_pair]
  simp only [add_assoc]

theorem Grid.pair_flip (s r : Grid) (F : Refresh) (f : Locks → ℝ) (d : Dial) (k : Locks) :
    (s.pair r).view F f d k = avg (fun i => s.view F f (d+r.q i) k) := by
  unfold Grid.view
  change avg (fun i : s.I × r.I => f (k * fill F (d + (s.q i.1 + r.q i.2)))) = _
  rw [avg_rev]
  simp only [add_assoc,add_comm (s.q _) (r.q _)]

end Katznelson.Eleven.Refreshing
end
