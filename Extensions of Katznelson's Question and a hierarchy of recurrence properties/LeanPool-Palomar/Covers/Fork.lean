module
public import Covers.Scale

/-! Closed, incompatible tests for a zero record and a pure one lag. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven Spin FiniteRotation

variable (A : Scale)

def First (x y : Pair) : Prop :=
  dist y.1 (quarter*x.1) ≤ A.ε/2 ∨ dist y.2 x.2 ≤ A.ε/2

def Second (x y : Pair) : Prop :=
  dist y.1 x.1 ≤ A.ε/4 ∧ dist y.2 (quarter⁻¹*x.2) ≤ A.ε/4

theorem disjoint {x y : Pair} (h : First A x y) (g : Second A x y) : False := by
  have ht : Turned A.ε x x := by
    rcases h with h|h
    · left
      exact (dist_triangle _ y.1 _).trans_lt (by linarith [g.1,dist_comm x.1 y.1,A.tol])
    right
    exact (dist_triangle _ y.2 _).trans_lt (by linarith [g.2,dist_comm x.2 y.2,A.tol])
  obtain ⟨i,hi⟩ := A.hit x
  exact (exclude A ht i (by unfold val; linarith [A.pos])).not_ge
    (by unfold val; linarith [A.pos])

def Split (x y : Pair) :=
  dist y.1 (quarter*x.1) < A.ε ∨ dist y.2 (quarter*x.2) < A.ε

theorem repel {x y : Pair} (h : Split A x y) (i : Index) (hx : A.τ ≤ val A i x)
    (hy : A.τ ≤ val A i y) : False := by
  rcases h with h|h
  · exact (exclude A (Or.inl h) i hx).not_ge (A.pos.le.trans hy)
  have hh : dist x.2 (quarter⁻¹*y.2) < A.ε := by
    rw [← spin_left quarter,mul_inv_cancel_left,dist_comm]
    exact h
  exact (exclude A (Or.inr hh) i hy).not_ge (A.pos.le.trans hx)

theorem apart {x : Pair} (h : Split A x x) : False := by
  obtain ⟨i,hi⟩ := A.hit x
  have he : A.τ ≤ val A i x := by unfold val; linarith [A.pos]
  exact repel A h i he he

variable {X : Type} [TopologicalSpace X] {x y : X → Pair}

theorem first_closed (hx : Continuous x) (hy : Continuous y) :
    IsClosed {z | First A (x z) (y z)} :=
  (isClosed_le (hy.fst.dist (continuous_const.mul hx.fst)) continuous_const).union
    (isClosed_le (hy.snd.dist hx.snd) continuous_const)

theorem second_closed (hx : Continuous x) (hy : Continuous y) :
    IsClosed {z | Second A (x z) (y z)} :=
  (isClosed_le (hy.fst.dist hx.fst) continuous_const).inter
    (isClosed_le (hy.snd.dist (continuous_const.mul hx.snd)) continuous_const)

end Katznelson.Eleven.Charts
end
