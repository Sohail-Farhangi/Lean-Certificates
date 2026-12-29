module
public import Covers.Ops
public import Covers.CubeTurn

/-! Many-argument fusion with a common order. A distinguished position carries the tail. -/
@[expose] public section
noncomputable section
namespace Katznelson.Iris
open Set Topology Filter Function Spin
open scoped Quaternion

structure Bundle (n : ℕ) (m : Order) where
  s : Order
  fold : (Option (Fin n) → Spin) → Spin
  cont : Continuous fold
  turn : ∀ a : ℤ, ∀ (x y : Option (Fin n) → Spin) j, y j = twist s.val a * x j → (∀ i, i ≠ j → y i = x i) →
    fold y = twist m.val a * fold x

def bundle (n : ℕ) (m : Order) : Bundle n m := Classical.choice (by
  obtain ⟨s,hs,_,f,hc,hr⟩ := finite_sphere (Option (Fin n) → Bool) m.property
  refine ⟨⟨⟨s,hs⟩,fun x => f (cube x),hc.comp cube_cont,?_⟩⟩
  intro a x y j h e
  rw [cube_turn a h e,hr])

namespace Bundle
variable {n : ℕ} {m : Order} (B : Bundle n m)

def fuse (x : Spin) (y : Fin n → Spin) := B.fold (fun i => i.elim x y)

theorem fuse_cont : Continuous (uncurry B.fuse) := by
  apply B.cont.comp
  apply continuous_pi
  rintro (_|i)
  · exact continuous_fst
  exact (continuous_apply i).comp continuous_snd

theorem fuse_left (a : ℤ) (x : Spin) (y : Fin n → Spin) :
    B.fuse (twist B.s.val a * x) y = twist m.val a * B.fuse x y := by
  apply B.turn a _ _ none rfl
  rintro (_|i) h
  · exact (h rfl).elim
  rfl

theorem fuse_right (a : ℤ) (x : Spin) {y z : Fin n → Spin} {j : Fin n}
    (h : z j = twist B.s.val a * y j) (e : ∀ i, i ≠ j → z i = y i) :
    B.fuse x z = twist m.val a * B.fuse x y := by
  apply B.turn a _ _ (some j) h
  rintro (_|i) hi
  · rfl
  exact e i (fun hh => hi (congrArg some hh))

end Bundle

end Katznelson.Iris
end
